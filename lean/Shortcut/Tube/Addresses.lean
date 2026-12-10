/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction

/-! # Quantitative separation of transverse addresses at every depth -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

inductive Lane | left | middle | right deriving DecidableEq

instance : Fintype Lane where
  elems := {.left,.middle,.right}
  complete l := by cases l <;> simp

def Lane.offset : Lane → ℝ | .left => -10 | .middle => 0 | .right => 10

def Lane.signs (f : Signs) : Lane → Signs
  | .left | .right => f
  | .middle => flip f 0

def Lane.port (l : Lane) (g : Regime) (k j : ℕ) : Port :=
  slot (point g k j l.offset) (l.signs (trackSigns (width g k) j))

theorem Lane.offset_bound (l : Lane) : |l.offset| ≤ 10 := by cases l <;> norm_num [offset]

theorem Lane.offset_gap {a b : Lane} (ne : a ≠ b) : 10 ≤ |a.offset-b.offset| := by
  cases a <;> cases b <;> first | exact (ne rfl).elim | norm_num [offset]

abbrev StageCell (g : Regime) (k : ℕ) := Fin (2*multiplicity g k+1)

def Address (g : Regime) : ℕ → Type
  | 0 => Unit
  | k+1 => Address g k × StageCell g k × Lane

instance addressFintype (g : Regime) : (k : ℕ) → Fintype (Address g k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    let _ := addressFintype g k
    inferInstanceAs (Fintype (Address g k × StageCell g k × Lane))

def addressPort (g : Regime) : (k : ℕ) → Address g k → Port
  | 0,_ => basePort
  | k+1, (p,j,l) => (addressPort g k p).comp (l.port g k j)

theorem addressPort_isometry (g : Regime) (k : ℕ) (a : Address g k) : Isometry (addressPort g k a) := by
  induction k with
  | zero =>
    apply Isometry.of_dist_eq
    intro v w
    simp [addressPort,basePort]
  | succ k ih =>
    obtain ⟨p,j,l⟩ := a
    exact (ih p).comp (slot_isometry _ _)

theorem address_child_center (g : Regime) (k : ℕ) (p : Address g k) (j : StageCell g k) (l : Lane) :
    addressPort g (k+1) (p,j,l) 0 = addressPort g k p (point g k j l.offset) := by
  simp [addressPort,Lane.port,slot_zero]

theorem address_child_displacement (g : Regime) (k : ℕ) (p : Address g k) (j : StageCell g k) (l : Lane) :
    dist (addressPort g (k+1) (p,j,l) 0) (addressPort g k p 0) < (36/100)*radius g k := by
  rw [address_child_center,(addressPort_isometry g k p).dist_eq,dist_zero_right]
  exact gridPoint_inside g k j j.isLt l.offset_bound

/-- Distinct finite addresses have center separation at least ten child radii.
The estimate is uniform over the fixed and variable schedules. -/
theorem address_center_gap (g : Regime) (k : ℕ) {a b : Address g k} (ne : a ≠ b) :
    10*radius g k ≤ dist (addressPort g k a 0) (addressPort g k b 0) := by
  induction k with
  | zero => exact (ne (Subsingleton.elim (α := Unit) _ _)).elim
  | succ k ih =>
    obtain ⟨p,j,l⟩ := a
    obtain ⟨q,i,m⟩ := b
    by_cases hp : p = q
    · subst q
      rw [address_child_center,address_child_center,(addressPort_isometry g k p).dist_eq]
      by_cases hj : j = i
      · subst i
        have hl : l ≠ m := by rintro rfl; exact ne rfl
        rw [point,gridPoint_same _ (radius_pos g (k+1)).le]
        exact mul_le_mul_of_nonneg_right (Lane.offset_gap hl) (radius_pos ..).le
      · have hs : snake (width g k) j ≠ snake (width g k) i :=
          fun e => hj (Fin.ext (snake_injective (width_pos g k) e))
        exact (by linarith [radius_pos g (k+1)] : 10*radius g (k+1) ≤ 20*radius g (k+1)).trans
          (gridPoint_separated hs _ (radius_pos ..).le l.offset_bound m.offset_bound)
    · have gap := ih hp
      have h₁ := address_child_displacement g k p j l
      have h₂ := address_child_displacement g k q i m
      have tri := dist_triangle (addressPort g k p 0) (addressPort g (k+1) (p,j,l) 0) (addressPort g k q 0)
      have tri' := dist_triangle (addressPort g (k+1) (p,j,l) 0) (addressPort g (k+1) (q,i,m) 0) (addressPort g k q 0)
      rw [dist_comm (addressPort g k p 0) (addressPort g (k+1) (p,j,l) 0)] at tri
      linarith only [gap,h₁,h₂,tri,tri',radius_contract g k,radius_pos g (k+1)]

theorem addressPort_injective (g : Regime) (k : ℕ) : Function.Injective (addressPort g k) := by
  intro a b he
  by_contra ne
  have h := address_center_gap g k ne
  rw [he,dist_self] at h
  linarith [radius_pos g k]

/-- This version applies directly to the two normal disks along horizontal rods. -/
theorem address_rod_gap (g : Regime) (k : ℕ) {a b : Address g k} (ne : a ≠ b)
    (x y : ℝ) (v w : Space 2) :
    10*radius g k-‖v‖-‖w‖ ≤ dist (xyz (x,addressPort g k a v)) (xyz (y,addressPort g k b w)) := by
  let A := addressPort g k a
  let B := addressPort g k b
  have h : 10*radius g k ≤ dist (A 0) (B 0) := address_center_gap g k ne
  have tri := dist_triangle (A 0) (A v) (B 0)
  have tri' := dist_triangle (A v) (B w) (B 0)
  rw [(addressPort_isometry g k a).dist_eq,dist_zero_left] at tri
  rw [(addressPort_isometry g k b).dist_eq,dist_zero_right] at tri'
  have hproj : dist (A v) (B w) ≤ dist (xyz (x,A v)) (xyz (y,B w)) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ]
    simp [xyz]
  linarith only [h,tri,tri',hproj]

end Shortcut.Tube
