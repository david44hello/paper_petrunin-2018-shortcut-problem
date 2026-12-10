/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # The transverse snake, its offsets, and separation of the domino connectors -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

abbrev Cell := ℕ × ℕ

/-- Reverse alternate rows, so successive rows share the endpoint column. -/
def snake (w j : ℕ) : Cell :=
  (if j / w % 2 = 0 then j % w else w - 1 - j % w, j / w)

def Edge (a b : Cell) : Prop :=
  (a.1+1 = b.1 ∧ a.2 = b.2) ∨ (b.1+1 = a.1 ∧ a.2 = b.2) ∨
  (a.1 = b.1 ∧ a.2+1 = b.2) ∨ (a.1 = b.1 ∧ b.2+1 = a.2)

theorem snake_bounds {w j : ℕ} (hw : 0 < w) (hj : j < w*w) :
    (snake w j).1 < w ∧ (snake w j).2 < w := by
  have hm := Nat.mod_lt j hw
  exact ⟨by dsimp [snake]; split <;> omega, (Nat.div_lt_iff_lt_mul hw).mpr hj⟩

theorem snake_injective {w : ℕ} (hw : 0 < w) : Function.Injective (snake w) := by
  intro j l h
  obtain ⟨hcol, hrow⟩ := Prod.ext_iff.mp h
  change j/w = l/w at hrow
  have hj := Nat.mod_lt j hw
  have hl := Nat.mod_lt l hw
  simp only [snake, hrow] at hcol
  have hmod : j % w = l % w := by split at hcol <;> omega
  have h1 := Nat.mod_add_div j w
  have h2 := Nat.mod_add_div l w
  have h3 := congrArg (w * ·) hrow
  omega

theorem snake_next {w : ℕ} (hw : 0 < w) (j : ℕ) : Edge (snake w j) (snake w (j+1)) := by
  have hm := Nat.mod_lt j hw
  have h := Nat.mod_add_div j w
  by_cases he : j%w+1 = w
  · have eq : j+1 = w*(j/w+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hr : (j+1)/w = j/w+1 := by rw [eq, Nat.mul_div_cancel_left _ hw]
    have hc : (j+1)%w = 0 := by rw [eq]; simp
    simp only [Edge, snake, hr, hc]
    right; right; left
    constructor
    · split_ifs <;> omega
    · trivial
  · have hl : j%w+1 < w := by omega
    have eq : j+1 = (j%w+1) + w*(j/w) := by omega
    have hr : (j+1)/w = j/w := by rw [eq, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hl, Nat.zero_add]
    have hc : (j+1)%w = j%w+1 := by rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    by_cases hp : j/w%2 = 0
    · left; simp [snake, hr, hc, hp]
    · right; left
      simp only [snake, hr, hc, ite_eq_right hp, and_true]
      omega

/-- Offset in units of the child radius, centered on the parent normal disk.
The paper uses transverse parameters `t = -10, 0, 10`. -/
def gridPoint (w : ℕ) (s : ℝ) (z : Cell) (t : ℝ) : Space 2 :=
  !₂[(40*(z.1:ℝ) + 20 - 20*(w:ℝ) + t)*s, (40*(z.2:ℝ) + 20 - 20*(w:ℝ))*s]

private theorem dist_sq_two (p q : Space 2) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem gridPoint_dist_sq (w : ℕ) (s : ℝ) (z z' : Cell) (t t' : ℝ) :
    dist (gridPoint w s z t) (gridPoint w s z' t') ^ 2 =
      ((40 * ((z.1:ℝ) - z'.1) + (t-t'))*s)^2 + (40*((z.2:ℝ) - z'.2)*s)^2 := by
  rw [dist_sq_two]
  simp [gridPoint]; ring

theorem gridPoint_same (w : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : Cell) (t t' : ℝ) :
    dist (gridPoint w s z t) (gridPoint w s z t') = |t-t'| * s := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hs)).mp
  rw [gridPoint_dist_sq]; simp [mul_pow]

theorem gridPoint_edge {z z' : Cell} (h : Edge z z') (w : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    dist (gridPoint w s z t) (gridPoint w s z' t) = 40*s := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 40*s)).mp
  rw [gridPoint_dist_sq]
  rcases h with h|h|h|h <;> obtain ⟨hx,hy⟩ := h <;> simp [← hx, ← hy]

private theorem coord_gap (p q : Space 2) (i : Fin 2) : p i - q i ≤ dist p q :=
  (le_abs_self _).trans (by simpa only [Real.dist_eq] using PiLp.dist_apply_le p q i)

/-- The bound also holds between the complete inner connector intervals. -/
theorem gridPoint_separated {z z' : Cell} (hn : z ≠ z') (w : ℕ) {s t t' : ℝ}
    (hs : 0 ≤ s) (ht : |t| ≤ 10) (ht' : |t'| ≤ 10) :
    20*s ≤ dist (gridPoint w s z t) (gridPoint w s z' t') := by
  have aux {v v' : Cell} {u u' : ℝ} (hu : |u| ≤ 10) (hu' : |u'| ≤ 10)
      (h : v'.1 < v.1 ∨ v'.2 < v.2) :
      20*s ≤ dist (gridPoint w s v u) (gridPoint w s v' u') := by
    obtain h|h := h
    · have hd : (v'.1:ℝ)+1 ≤ v.1 := by exact_mod_cast h
      apply le_trans _ (coord_gap _ _ 0)
      simp [gridPoint]
      nlinarith [mul_nonneg (by linarith [(abs_le.mp hu).1,(abs_le.mp hu').2] :
        0 ≤ 40*(v.1:ℝ)+u-40*v'.1-u'-20) hs]
    · have hd : (v'.2:ℝ)+1 ≤ v.2 := by exact_mod_cast h
      apply le_trans _ (coord_gap _ _ 1)
      simp [gridPoint]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hs]
  by_cases h : z'.1 < z.1 ∨ z'.2 < z.2
  · exact aux ht ht' h
  · rw [dist_comm]; apply aux ht' ht
    have := Prod.ext_iff.not.mp hn
    omega

/-- Every subcenter and every point of an inner step is strictly within
the prescribed fraction of the parent radius for both scale schedules. -/
theorem gridPoint_inside (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1)
    {t : ℝ} (ht : |t| ≤ 10) :
    ‖gridPoint (width g k) (radius g (k+1)) (snake (width g k) j) t‖ <
      (36/100) * radius g k := by
  let w := width g k
  let z := snake w j
  let s := radius g (k+1)
  have hs : 0 < s := radius_pos .. 
  obtain ⟨hx,hy⟩ : z.1 < w ∧ z.2 < w :=
    snake_bounds (width_pos ..) (hj.trans_le (packing_capacity ..))
  have hX : (z.1:ℝ)+1 ≤ w := by exact_mod_cast hx
  have hY : (z.2:ℝ)+1 ≤ w := by exact_mod_cast hy
  have xy (m : ℕ) (v : ℝ) (hm : (m:ℝ)+1 ≤ w) (hv : |v| ≤ 10) :
      |(40*(m:ℝ)+20-20*(w:ℝ)+v)*s| ≤ 20*(w:ℝ)*s := by
    rw [abs_mul, abs_of_pos hs]
    apply mul_le_mul_of_nonneg_right _ hs.le
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2, Nat.cast_nonneg (α := ℝ) m]
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (xy _ _ hX ht)
  have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (xy _ _ hY (by norm_num : |(0:ℝ)| ≤ 10))
  simp only [sq_abs, add_zero] at h1 h2
  have he : 80*(w:ℝ)*s = radius g k := width_scale .. 
  change ‖gridPoint w s z t‖ < _
  rw [← he]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [gridPoint] at *
  nlinarith [mul_pos (mul_pos (by exact_mod_cast width_pos g k : 0 < (w:ℝ)) hs)
    (mul_pos (by exact_mod_cast width_pos g k : 0 < (w:ℝ)) hs)]



/-- A closed domino, allowing a singleton for the unpaired passing track. -/
def Domino (a b : Cell) : Prop := a = b ∨ Edge a b

private theorem integer_in_domino {A B z : Cell} (he : Domino A B)
    (hx : min A.1 B.1 ≤ z.1 ∧ z.1 ≤ max A.1 B.1)
    (hy : min A.2 B.2 ≤ z.2 ∧ z.2 ≤ max A.2 B.2) : z = A ∨ z = B := by
  rcases he with rfl|h|h|h|h <;> simp only [Prod.ext_iff] <;> omega

private theorem domino_axis_gap {A B C D : Cell} (h1 : Domino A B) (h2 : Domino C D)
    (dis : ∀ z, z = A ∨ z = B → z ≠ C ∧ z ≠ D) :
    max A.1 B.1 < min C.1 D.1 ∨ max C.1 D.1 < min A.1 B.1 ∨
    max A.2 B.2 < min C.2 D.2 ∨ max C.2 D.2 < min A.2 B.2 := by
  by_contra! h
  let z : Cell := (max (min A.1 B.1) (min C.1 D.1), max (min A.2 B.2) (min C.2 D.2))
  have hp : z = A ∨ z = B := integer_in_domino h1 (by dsimp [z]; omega) (by dsimp [z]; omega)
  have hq : z = C ∨ z = D := integer_in_domino h2 (by dsimp [z]; omega) (by dsimp [z]; omega)
  exact hq.elim (dis z hp).1 (dis z hp).2

/-- Affine transverse step; the rounded U-turn uses only transverse coordinates
on this segment. -/
def transverse (p q : Space 2) (t : ℝ) : Space 2 := (1-t) • p + t • q

private theorem blend_bounds (a b : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (min a b : ℕ) ≤ (1-t)*(a:ℝ)+t*b ∧ (1-t)*(a:ℝ)+t*b ≤ (max a b : ℕ) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    have hl : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast h)
    constructor <;> nlinarith [mul_nonneg hl ht.1, mul_nonneg hl (sub_nonneg.mpr ht.2)]
  · rw [min_eq_right h,max_eq_left h]
    have hl : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast h)
    constructor <;> nlinarith [mul_nonneg hl ht.1, mul_nonneg hl (sub_nonneg.mpr ht.2)]

/-- Distinct nonincident unit grid edges in the same translated lattice,
including unpaired vertices, have full mesh separation at every pair of parameters. -/
theorem domino_separation (w : ℕ) {s : ℝ} (hs : 0 ≤ s) (off : ℝ)
    {A B C D : Cell} (h1 : Domino A B) (h2 : Domino C D)
    (dis : ∀ z, z = A ∨ z = B → z ≠ C ∧ z ≠ D)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    40*s ≤ dist (transverse (gridPoint w s A off) (gridPoint w s B off) u)
      (transverse (gridPoint w s C off) (gridPoint w s D off) v) := by
  let pt (a b : Cell) (t : ℝ) := transverse (gridPoint w s a off) (gridPoint w s b off) t
  have aux {a b c d : Cell} {u v : ℝ} (ht : u ∈ Set.Icc 0 1) (ht' : v ∈ Set.Icc 0 1)
      (hh : max a.1 b.1 < min c.1 d.1 ∨ max a.2 b.2 < min c.2 d.2) :
      40*s ≤ dist (pt a b u) (pt c d v) := by
    rw [dist_comm]
    have gap {a b c d : ℕ} (h : max a b < min c d) :
        40*s ≤ 40 * (((1-v)*(c:ℝ)+v*d)-((1-u)*(a:ℝ)+u*b))*s := by
      have he : ((max a b : ℕ):ℝ)+1 ≤ (min c d : ℕ) := by exact_mod_cast h
      have hg : 1 ≤ ((1-v)*(c:ℝ)+v*d)-((1-u)*(a:ℝ)+u*b) := by
        linarith [(blend_bounds a b ht).2, (blend_bounds c d ht').1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hg) hs]
    rcases hh with h|h
    · apply le_trans _ (coord_gap _ _ 0)
      change _ ≤ (1-v)*_ + v*_ - ((1-u)*_+u*_)
      simp [gridPoint]; linarith only [gap h]
    · apply le_trans _ (coord_gap _ _ 1)
      change _ ≤ (1-v)*_ + v*_ - ((1-u)*_+u*_)
      simp [gridPoint]; linarith only [gap h]
  rcases domino_axis_gap h1 h2 dis with h|h|h|h
  · exact aux hu hv (Or.inl h)
  · rw [dist_comm]; exact aux hv hu (Or.inl h)
  · exact aux hu hv (Or.inr h)
  · rw [dist_comm]; exact aux hv hu (Or.inr h)

/-- The two outer pairings start at index 0 and index 1 respectively.
Distinct matched pairs have full mesh separation, including row changes. -/
theorem paired_steps_separated (w : ℕ) (hw : 0 < w) {s : ℝ} (hs : 0 ≤ s) (off : ℝ)
    (start i j : ℕ) (hne : i ≠ j) {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    let step := fun (r : ℕ) (t : ℝ) ↦ transverse
      (gridPoint w s (snake w (start+2*r)) off) (gridPoint w s (snake w (start+2*r+1)) off) t
    40*s ≤ dist (step i u) (step j v) := by
  apply domino_separation w hs off (Or.inr (snake_next hw _)) (Or.inr (snake_next hw _)) _ hu hv
  intro z hz
  rcases hz with rfl|rfl <;> constructor <;> intro he <;> have := snake_injective hw he <;> omega

end Shortcut.Tube
