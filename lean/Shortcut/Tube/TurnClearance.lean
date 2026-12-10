/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Turn

/-! # Transverse separation across arbitrary sections of one rounded U-turn -/

@[expose] public section
noncomputable section
namespace Shortcut.RoundedTurn

/-- Component distances to the half-strip behind the turn's plateau. -/
def residual (A D : ℝ) (p : Space 3) : Space 2 :=
  !₂[max (p 0) 0, max 0 (max (A - p 1) (p 1 - (D-A)))]

/-- Normal offset read from space, independently of the traversal parameter. -/
def transverseRead (A D : ℝ) (p : Space 3) : Space 2 := !₂[‖residual A D p‖-A, p 2]

private lemma residual_sq (A D : ℝ) (p : Space 3) :
    ‖residual A D p‖^2 = (max (p 0) 0)^2 + (max 0 (max (A-p 1) (p 1-(D-A))))^2 := by
  simp [residual,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

private lemma max_dist (a b c d r : ℝ) (h : |a-c| ≤ r) (h' : |b-d| ≤ r) :
    |max a b-max c d| ≤ r := (abs_max_sub_max_le_max ..).trans (max_le h h')

/-- Joint non-expansiveness of signed radial displacement and the binormal
coordinate. In particular it holds even for points on *different* turn pieces. -/
theorem transverseRead_nonexpansive (A D : ℝ) (p q : Space 3) :
    dist (transverseRead A D p) (transverseRead A D q) ≤ dist p q := by
  have hx : |max (p 0) 0-max (q 0) 0| ≤ |p 0-q 0| := max_dist _ _ _ _ _ le_rfl (by simp)
  have hy : |max 0 (max (A-p 1) (p 1-(D-A)))-max 0 (max (A-q 1) (q 1-(D-A)))| ≤ |p 1-q 1| := by
    apply max_dist
    · simp
    · apply max_dist
      · rw [show A-p 1-(A-q 1) = -(p 1-q 1) by ring,abs_neg]
      · simp
  let u := residual A D p
  let v := residual A D q
  have hn := abs_norm_sub_norm_le u v
  have hx₂ := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hx
  have hy₂ := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hy
  simp only [sq_abs] at hx₂ hy₂
  have hn₂ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hn
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at hn₂
  change (‖u‖-‖v‖)^2 ≤ (max (p 0) 0-max (q 0) 0)^2 +
    (max 0 (max (A-p 1) (p 1-(D-A)))-max 0 (max (A-q 1) (q 1-(D-A))))^2 at hn₂
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp [transverseRead,EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Real.dist_eq]
  dsimp [u,v] at hn₂
  linarith

private lemma norm_residual {A D : ℝ} (p : Space 3) {r : ℝ} (hr : 0 ≤ r)
    (h : (max (p 0) 0)^2 + (max 0 (max (A-p 1) (p 1-(D-A))))^2 = r^2) :
    ‖residual A D p‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr).mp ((residual_sq ..).trans h)

/-- Radial recovery on a parallel quarter-circle with any positive radius,
including enlarged parallel tubes. -/
theorem transverseRead_first {A D r sn cs z : ℝ} (hD : 2*A ≤ D) (hr : 0 ≤ r)
    (hs : 0 ≤ sn) (hc : 0 ≤ cs) (hu : sn^2+cs^2 = 1) :
    transverseRead A D !₂[r*sn,A-r*cs,z] = !₂[r-A,z] := by
  have hx := mul_nonneg hr hs
  have hy := mul_nonneg hr hc
  have hh : ‖residual A D !₂[r*sn,A-r*cs,z]‖ = r := by
    apply norm_residual _ hr
    change (max (r*sn) 0)^2 + (max 0 (max (A-(A-r*cs)) ((A-r*cs)-(D-A))))^2 = _
    rw [max_eq_left hx,sub_sub_cancel,max_eq_left (by linarith : A-r*cs-(D-A) ≤ r*cs),
      max_eq_right hy,mul_pow,mul_pow,← mul_add,hu,mul_one]
  simp [transverseRead,hh]

theorem transverseRead_last {A D r sn cs z : ℝ} (hD : 2*A ≤ D) (hr : 0 ≤ r)
    (hs : 0 ≤ sn) (hc : 0 ≤ cs) (hu : sn^2+cs^2 = 1) :
    transverseRead A D !₂[r*sn,D-A+r*cs,z] = !₂[r-A,z] := by
  have hx := mul_nonneg hr hs
  have hy := mul_nonneg hr hc
  have hh : ‖residual A D !₂[r*sn,D-A+r*cs,z]‖ = r := by
    apply norm_residual _ hr
    change (max (r*sn) 0)^2 + (max 0 (max (A-(D-A+r*cs)) ((D-A+r*cs)-(D-A))))^2 = _
    rw [max_eq_left hx,add_sub_cancel_left,max_eq_right (by linarith : A-(D-A+r*cs) ≤ r*cs),
      max_eq_right hy,mul_pow,mul_pow,← mul_add,hu,mul_one]
  simp [transverseRead,hh]

theorem transverseRead_middle {A D r y z : ℝ} (hr : 0 ≤ r) (hy : y ∈ Set.Icc A (D-A)) :
    transverseRead A D !₂[r,y,z] = !₂[r-A,z] := by
  have hh : ‖residual A D !₂[r,y,z]‖ = r := by
    apply norm_residual _ hr
    change (max r 0)^2 + (max 0 (max (A-y) (y-(D-A))))^2 = _
    rw [max_eq_left hr,max_eq_left (max_le (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2))]
    ring
  simp [transverseRead,hh]

/-- The readout is exact on all five pieces of the parametrized disk model. -/
theorem transverseRead_point {R D : ℝ} (hR : 0 < R) (hD : 10*R ≤ D)
    (s : Site R D) (w : DiskCoord R) :
    transverseRead (4*R) D (point s w) = !₂[w.u,w.z] := by
  have hu : -R ≤ w.u ∧ w.u ≤ R := by constructor <;> nlinarith [w.inside,sq_nonneg w.z]
  have hr : 0 < 4*R+w.u := by linarith
  suffices hm : ‖residual (4*R) D (point s w)‖ = 4*R+w.u by
    cases s <;> simpa [transverseRead,point] using congrArg (fun a : ℝ => (!₂[a-4*R,w.z] : Space 2)) hm
  apply norm_residual _ hr.le
  let A := 4*R
  have below {y : ℝ} (hy : y ≤ A) : max 0 (max (A-y) (y-(D-A))) = A-y := by
    rw [max_eq_left (by dsimp [A] at *; linarith : y-(D-A) ≤ A-y),max_eq_right (sub_nonneg.mpr hy)]
  have above {y : ℝ} (hy : D-A ≤ y) : max 0 (max (A-y) (y-(D-A))) = y-(D-A) := by
    rw [max_eq_right (by dsimp [A] at *; linarith : A-y ≤ y-(D-A)),max_eq_right (sub_nonneg.mpr hy)]
  cases s with
  | incoming x hx =>
    change (max x 0)^2 + (max 0 (max (A- -w.u) (-w.u-(D-A))))^2 = _
    rw [max_eq_right hx.le,below (by dsimp [A]; linarith)]
    simp [A]
  | outgoing x hx =>
    change (max x 0)^2 + (max 0 (max (A-(D+w.u)) (D+w.u-(D-A))))^2 = _
    rw [max_eq_right hx.le,above (by dsimp [A]; linarith)]
    dsimp [A]
    ring
  | plateau y hy hy' =>
    change (max (4*R+w.u) 0)^2 + (max 0 (max (4*R-y) (y-(D-4*R))))^2 = _
    rw [max_eq_left hr.le,max_eq_left (max_le (by linarith : 4*R-y ≤ 0) (by linarith : y-(D-4*R) ≤ 0))]
    ring
  | first q =>
    have hx := mul_nonneg hr.le q.x_nonneg
    have hy := mul_nonneg hr.le q.y_nonneg
    let v := A-(4*R+w.u)*q.y
    change (max ((4*R+w.u)*q.x) 0)^2 + (max 0 (max (A-v) (v-(D-A))))^2 = _
    rw [max_eq_left hx,below (sub_le_self _ hy)]
    dsimp [v]
    rw [sub_sub_cancel,mul_pow,mul_pow,← mul_add,q.unit,mul_one]
  | second q =>
    have hx := mul_nonneg hr.le q.x_nonneg
    have hy := mul_nonneg hr.le q.y_nonneg
    let v := D-A+(4*R+w.u)*q.y
    change (max ((4*R+w.u)*q.x) 0)^2 + (max 0 (max (A-v) (v-(D-A))))^2 = _
    rw [max_eq_left hx,above (le_add_of_nonneg_right hy)]
    dsimp [v]
    rw [add_sub_cancel_left,mul_pow,mul_pow,← mul_add,q.unit,mul_one]

theorem offset_separation {R D : ℝ} (hR : 0 < R) (hD : 10*R ≤ D)
    (s t : Site R D) (v w : DiskCoord R) :
    dist (!₂[v.u,v.z] : Space 2) !₂[w.u,w.z] ≤ dist (point s v) (point t w) := by
  simpa only [transverseRead_point hR hD] using transverseRead_nonexpansive (4*R) D (point s v) (point t w)

end Shortcut.RoundedTurn
