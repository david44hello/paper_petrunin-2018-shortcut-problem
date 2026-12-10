/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Five-region normal disks for a rounded planar U-turn -/

@[expose] public section
noncomputable section
namespace Shortcut
namespace RoundedTurn
open scoped RealInnerProductSpace

/-- Directions on a closed circular quadrant, recorded without angular branch choices. -/
@[ext] structure Ray where
  x : ℝ
  y : ℝ
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  unit : x^2 + y^2 = 1

private theorem Ray.x_le (q : Ray) : q.x ≤ 1 := by nlinarith [q.unit, sq_nonneg q.y]
private theorem Ray.y_le (q : Ray) : q.y ≤ 1 := by nlinarith [q.unit, sq_nonneg q.x]

/-- Junction disks belong to the closed circular pieces. The straight pieces
omit precisely those endpoints. The turning plane has longitudinal coordinate 4R. -/
inductive Site (R D : ℝ)
  | incoming (s : ℝ) (hs : s < 0)
  | first (q : Ray)
  | plateau (y : ℝ) (hl : 4*R < y) (hr : y < D-4*R)
  | second (q : Ray)
  | outgoing (s : ℝ) (hs : s < 0)

structure DiskCoord (R : ℝ) where
  u : ℝ
  z : ℝ
  inside : u^2 + z^2 ≤ R^2

/-- The normal-disk map. On each circular piece u is signed radial displacement
and z is displacement in the binormal direction. -/
def point {R D : ℝ} (p : Site R D) (w : DiskCoord R) : Space 3 :=
  match p with
  | .incoming s _ => !₂[s, -w.u, w.z]
  | .first q => !₂[(4*R+w.u)*q.x, 4*R-(4*R+w.u)*q.y, w.z]
  | .plateau y _ _ => !₂[4*R+w.u, y, w.z]
  | .second q => !₂[(4*R+w.u)*q.x, D-4*R+(4*R+w.u)*q.y, w.z]
  | .outgoing s _ => !₂[s, D+w.u, w.z]

private lemma disk_bounds {R : ℝ} (hr : 0 < R) (w : DiskCoord R) :
    -R ≤ w.u ∧ w.u ≤ R ∧ -R ≤ w.z ∧ w.z ≤ R := by
  have h := w.inside
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg w.u, sq_nonneg w.z]

private def region (R D : ℝ) (p : Space 3) : ℕ :=
  if p 0 < 0 then (if p 1 ≤ 4*R then 0 else 4)
  else if p 1 ≤ 4*R then 1 else if p 1 < D-4*R then 2 else 3

private def label {R D : ℝ} : Site R D → ℕ
  | .incoming .. => 0
  | .first .. => 1
  | .plateau .. => 2
  | .second .. => 3
  | .outgoing .. => 4

private lemma region_point {R D : ℝ} (hr : 0 < R) (hd : 10*R ≤ D) (p : Site R D) (w : DiskCoord R) :
    region R D (point p w) = label p := by
  obtain ⟨hu, hu', _, _⟩ := disk_bounds hr w
  have hrad : 0 ≤ 4*R+w.u := by linarith
  cases p with
  | incoming s hs => simp [region, point, label, hs, show -w.u ≤ 4*R by linarith]
  | outgoing s hs => simp [region, point, label, hs, show ¬ D+w.u ≤ 4*R by linarith]
  | plateau y hl hh => simp [region, point, label, not_lt.mpr hrad, not_le.mpr hl, hh]
  | first q =>
    have hx := mul_nonneg hrad q.x_nonneg
    have hy := mul_nonneg hrad q.y_nonneg
    simp [region, point, label, not_lt.mpr hx, show 4*R-(4*R+w.u)*q.y ≤ 4*R by linarith]
  | second q =>
    have hx := mul_nonneg hrad q.x_nonneg
    have hy := mul_nonneg hrad q.y_nonneg
    simp [region, point, label, not_lt.mpr hx, show ¬ D-4*R+(4*R+w.u)*q.y ≤ 4*R by linarith,
      show ¬ D-4*R+(4*R+w.u)*q.y < D-4*R by linarith]

private lemma ray_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q : Ray}
    (hx : a*p.x = b*q.x) (hy : a*p.y = b*q.y) : p = q := by
  have hsq : a^2 = b^2 := calc
    _ = (a*p.x)^2 + (a*p.y)^2 := by rw [mul_pow, mul_pow, ← mul_add, p.unit, mul_one]
    _ = (b*q.x)^2 + (b*q.y)^2 := by rw [hx, hy]
    _ = _ := by rw [mul_pow, mul_pow, ← mul_add, q.unit, mul_one]
  have hab : a = b := by nlinarith
  subst b
  exact Ray.ext (mul_left_cancel₀ ha.ne' hx) (mul_left_cancel₀ ha.ne' hy)

/-- Equality of two points in closed normal disks forces equality of their sites. -/
theorem site_eq_of_point_eq {R D : ℝ} (hr : 0 < R) (hd : 10*R ≤ D)
    {p q : Site R D} {v w : DiskCoord R} (h : point p v = point q w) : p = q := by
  have ht := (region_point hr hd p v).symm.trans ((congrArg (region R D) h).trans (region_point hr hd q w))
  have hx := congrArg (fun x : Space 3 => x 0) h
  have hy := congrArg (fun x : Space 3 => x 1) h
  have hv : 0 < 4*R+v.u := by linarith [(disk_bounds hr v).1]
  have hw : 0 < 4*R+w.u := by linarith [(disk_bounds hr w).1]
  cases p <;> cases q <;> norm_num [label] at ht
  all_goals congr 1
  all_goals (apply ray_unique hv hw hx; dsimp [point] at hy; linarith)

def disk {R D : ℝ} (p : Site R D) : Set (Space 3) := Set.range (point p)

theorem disjoint_disks {R D : ℝ} (hr : 0 < R) (hd : 10*R ≤ D)
    {p q : Site R D} (hpq : p ≠ q) : Disjoint (disk p) (disk q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨w,hw⟩
  exact hpq (site_eq_of_point_eq hr hd hw.symm)

/-- Centerline point, and outward planar unit normal. The third coordinate is binormal. -/
def center {R D : ℝ} : Site R D → Space 3
  | .incoming s _ => !₂[s,0,0]
  | .first q => !₂[4*R*q.x,4*R-4*R*q.y,0]
  | .plateau y _ _ => !₂[4*R,y,0]
  | .second q => !₂[4*R*q.x,D-4*R+4*R*q.y,0]
  | .outgoing s _ => !₂[s,D,0]

def planarNormal {R D : ℝ} : Site R D → Space 2
  | .incoming .. => !₂[0,-1]
  | .first q => !₂[q.x,-q.y]
  | .plateau .. => !₂[1,0]
  | .second q => !₂[q.x,q.y]
  | .outgoing .. => !₂[0,1]

def tangent {R D : ℝ} (p : Site R D) : Space 3 := !₂[-(planarNormal p) 1,(planarNormal p) 0,0]

private theorem deriv_vec3 {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun θ => (!₂[a θ,b θ,c θ] : Space 3)) (!₂[a',b',c'] : Space 3) t := by
  have h : HasDerivAt (fun θ => (![a θ,b θ,c θ] : Fin 3 → ℝ)) ![a',b',c'] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The incoming bend, with angle increasing from zero to π/2. -/
def firstArc (R θ : ℝ) : Space 3 := !₂[4*R*Real.sin θ,4*R-4*R*Real.cos θ,0]

/-- The outgoing bend runs from the transverse plateau to the returning track. -/
def secondArc (R D θ : ℝ) : Space 3 := !₂[4*R*Real.cos θ,D-4*R+4*R*Real.sin θ,0]

/-- Both smooth arclength-scaled tangents agree with those used for the normal disks. -/
theorem arc_derivatives (R D θ : ℝ) :
    HasDerivAt (firstArc R) (!₂[4*R*Real.cos θ,4*R*Real.sin θ,0] : Space 3) θ ∧
    HasDerivAt (secondArc R D) (!₂[-(4*R*Real.sin θ),4*R*Real.cos θ,0] : Space 3) θ := by
  constructor <;> apply deriv_vec3
  · exact (Real.hasDerivAt_sin θ).const_mul _
  · simpa using ((Real.hasDerivAt_cos θ).const_mul (4*R)).const_sub (4*R)
  · exact hasDerivAt_const _ _
  · simpa using (Real.hasDerivAt_cos θ).const_mul (4*R)
  · exact ((Real.hasDerivAt_sin θ).const_mul (4*R)).const_add _
  · exact hasDerivAt_const _ _

/-- Angle coordinates of the two circular sites, in traversal order. -/
def firstRay (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi/2)) : Ray :=
  ⟨Real.sin θ, Real.cos θ, Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩, Real.sin_sq_add_cos_sq θ⟩

def secondRay (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi/2)) : Ray :=
  let q := firstRay θ hθ
  ⟨q.y,q.x,q.y_nonneg,q.x_nonneg, (add_comm ..).trans q.unit⟩

theorem arc_sites (R D θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi/2)) :
    center (Site.first (R:=R) (D:=D) (firstRay θ hθ)) = firstArc R θ ∧
    center (Site.second (R:=R) (D:=D) (secondRay θ hθ)) = secondArc R D θ ∧
    HasDerivAt (firstArc R) ((4*R) • tangent (Site.first (R:=R) (D:=D) (firstRay θ hθ))) θ ∧
    HasDerivAt (secondArc R D) ((4*R) • tangent (Site.second (R:=R) (D:=D) (secondRay θ hθ))) θ := by
  refine ⟨rfl,rfl,(arc_derivatives R D θ).1.congr_deriv ?_,(arc_derivatives R D θ).2.congr_deriv ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [tangent,planarNormal,firstRay,secondRay]

/-- The two arcs meet their tracks at longitudinal coordinate zero and meet
the transverse plateau at 4R. The plateau endpoints are separated by D-8R. -/
theorem arc_endpoints (R D : ℝ) :
    firstArc R 0 = !₂[0,0,0] ∧ firstArc R (Real.pi/2) = !₂[4*R,4*R,0] ∧
    secondArc R D 0 = !₂[4*R,D-4*R,0] ∧ secondArc R D (Real.pi/2) = !₂[0,D,0] := by
  simp [firstArc,secondArc]

/-- Euclidean isometries place the five-region turn at either orientation of
any flat slab while preserving separation of the closed disks. -/
theorem disjoint_placed_disks {R D : ℝ} (hr : 0 < R) (hd : 10*R ≤ D)
    {p q : Site R D} (hpq : p ≠ q) {e : Space 3 → Space 3} (he : Isometry e) :
    Disjoint (e '' disk p) (e '' disk q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  exact Set.disjoint_left.mp (disjoint_disks hr hd hpq) hx (he.injective h ▸ hy)

private theorem plane_unit {R D : ℝ} (p : Site R D) :
    (planarNormal p 0)^2 + (planarNormal p 1)^2 = 1 := by
  cases p <;> simp [planarNormal, Ray.unit]

private theorem point_offset {R D : ℝ} (p : Site R D) (w : DiskCoord R) :
    point p w - center p = !₂[w.u * planarNormal p 0, w.u * planarNormal p 1, w.z] := by
  ext i
  fin_cases i <;> cases p <;> simp [point,center,planarNormal] <;> ring

/-- The parametrized section is precisely the closed Euclidean disk orthogonal
to the directed tangent, including the joins of the straight and circular pieces. -/
theorem disk_eq_normal_disk {R D : ℝ} (hr : 0 < R) (p : Site R D) :
    disk p = {x | ⟪x-center p,tangent p⟫ = 0 ∧ ‖x-center p‖ ≤ R} := by
  let n := planarNormal p
  have hn := plane_unit p
  change n 0 ^ 2 + n 1 ^ 2 = 1 at hn
  have hin (y : Space 3) : ⟪y,tangent p⟫ = -(n 1)*y 0 + n 0*y 1 := by
    simp [tangent,n,PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]
  have hsq (y : Space 3) : ‖y‖^2 = y 0^2 + y 1^2 + y 2^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,add_assoc]
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    change _ ∧ _
    rw [point_offset, hin]
    constructor
    · change -(n 1)*(w.u*n 0)+n 0*(w.u*n 1)=0
      ring
    · apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
      rw [hsq]
      change (w.u*n 0)^2 + (w.u*n 1)^2 + w.z^2 ≤ R^2
      simpa only [mul_pow, ← mul_add, hn, mul_one] using! (show w.u^2 + w.z^2 ≤ R^2 from w.inside)
  · rintro ⟨hperp,hlen⟩
    let y := x-center p
    have hp : -(n 1)*y 0 + n 0*y 1 = 0 := (hin y).symm.trans hperp
    let u := n 0*y 0+n 1*y 1
    have h0 : u*n 0=y 0 := by dsimp [u]; linear_combination (y 0)*hn + (n 1)*hp
    have h1 : u*n 1=y 1 := by dsimp [u]; linear_combination (y 1)*hn - (n 0)*hp
    have hlen' := (sq_le_sq₀ (norm_nonneg y) hr.le).mpr hlen
    rw [hsq, ← h0, ← h1, mul_pow, mul_pow, ← mul_add, hn, mul_one] at hlen'
    let w : DiskCoord R := ⟨u,y 2,hlen'⟩
    refine ⟨w, sub_left_injective (b := center p) ?_⟩
    change point p w - center p = y
    rw [point_offset]
    change !₂[u*n 0,u*n 1,y 2] = y
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl

/-- Bounds in turn coordinates, including the one-radius overhang past the turning plane. -/
theorem point_bounds {R D : ℝ} (hr : 0 < R) (hd : 10*R ≤ D) (p : Site R D) (w : DiskCoord R) :
    (point p w) 0 ≤ 4*R+R ∧ (point p w) 1 ∈ Set.Icc (-R) (D+R) ∧ |(point p w) 2| ≤ R := by
  obtain ⟨hu, hu', hz, hz'⟩ := disk_bounds hr w
  have hrad : 0 ≤ 4*R+w.u := by linarith
  have proj (q : Ray) : 0 ≤ (4*R+w.u)*q.x ∧ (4*R+w.u)*q.x ≤ 4*R+w.u ∧
      0 ≤ (4*R+w.u)*q.y ∧ (4*R+w.u)*q.y ≤ 4*R+w.u :=
    ⟨mul_nonneg hrad q.x_nonneg, mul_le_of_le_one_right hrad q.x_le,
      mul_nonneg hrad q.y_nonneg, mul_le_of_le_one_right hrad q.y_le⟩
  cases p <;> simp [point, Set.mem_Icc, abs_le, hz, hz'] <;>
    (try specialize proj ‹Ray›) <;> repeat' apply And.intro
  all_goals linarith

end RoundedTurn
end Shortcut
