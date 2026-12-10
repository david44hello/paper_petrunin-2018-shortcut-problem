/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Euclidean coordinates along a transverse grid step -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped RealInnerProductSpace

/-- Linear part of a distance-preserving self-map of Euclidean space. -/
def linearPart {n : ℕ} {P : Space n → Space n} (hP : Isometry P) : Space n ≃ₗᵢ[ℝ] Space n :=
  hP.affineIsometryOfStrictConvexSpace.linearIsometry.toLinearIsometryEquiv rfl

theorem linearPart_add_origin {n : ℕ} {P : Space n → Space n} (hP : Isometry P) (v : Space n) :
    linearPart hP v + P 0 = P v := by
  have h := hP.affineIsometryOfStrictConvexSpace.map_vadd 0 v
  change linearPart hP v + P 0 = P v
  simpa [linearPart] using h.symm

theorem linearPart_add {n : ℕ} {P : Space n → Space n} (hP : Isometry P) (v w : Space n) :
    P (v+w) = P v + linearPart hP w := by
  rw [← linearPart_add_origin hP (v+w),map_add,← linearPart_add_origin hP v]
  abel

def firstTwo (z : Space 3) : Space 2 := !₂[z 1,z 2]

def alongVec (d u : Space 2) : Space 2 :=
  !₂[d 0*u 0-d 1*u 1, d 1*u 0+d 0*u 1]

def acrossVec (d u : Space 2) : Space 2 :=
  !₂[d 0*u 0+d 1*u 1, -(d 1)*u 0+d 0*u 1]

/-- Passage between the original normal coordinates and grid-step coordinates. -/
def along (d : Space 2) (hd : ‖d‖ = 1) : Space 2 ≃ₗᵢ[ℝ] Space 2 := by
  have unit : (d 0)^2+(d 1)^2=1 := by
    have hh : ‖d‖^2 = 1 := by rw [hd]; norm_num
    simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] using hh
  exact {
    toFun := alongVec d
    invFun := acrossVec d
    left_inv := fun u => by
      ext i
      fin_cases i <;> simp [alongVec,acrossVec] <;> first
        | linear_combination (u 0)*unit
        | linear_combination (u 1)*unit
    right_inv := fun u => by
      ext i
      fin_cases i <;> simp [alongVec,acrossVec] <;> first
        | linear_combination (u 0)*unit
        | linear_combination (u 1)*unit
    map_add' := fun x y => by ext i; fin_cases i <;> simp [alongVec] <;> ring
    map_smul' := fun s x => by ext i; fin_cases i <;> simp [alongVec] <;> ring
    norm_map' := fun x => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [alongVec,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      linear_combination ((x 0)^2+(x 1)^2)*unit }

theorem along_basis (d : Space 2) (hd : ‖d‖ = 1) : along d hd !₂[1,0] = d := by
  ext i
  fin_cases i <;> simp [along,alongVec]

theorem radial_component (d : Space 2) (hd : ‖d‖ = 1) (v : Space 2) :
    (along d hd).symm v 0 = ⟪v,d⟫ := by
  change acrossVec d v 0 = _
  simp [acrossVec,PiLp.inner_apply,Fin.sum_univ_two]

def world (P : Port) (x side : ℝ) (p : Space 2) (U : Space 2 ≃ₗᵢ[ℝ] Space 2)
    (o : Space 2) (z : Space 3) : Space 3 :=
  xyz (x + side*z 0, P (p+U (o+firstTwo z)))

theorem world_isometry (P : Port) (hP : Isometry P) (x side : ℝ) (hs : side^2=1)
    (p : Space 2) (U : Space 2 ≃ₗᵢ[ℝ] Space 2) (o : Space 2) :
    Isometry (world P x side p U o) := by
  apply Isometry.of_dist_eq
  intro v w
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have xyz2 (a b : Cylinder) : dist (xyz a) (xyz b)^2 = (a.1-b.1)^2 + ‖a.2-b.2‖^2 := by
    simp [xyz,EuclideanSpace.dist_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Real.dist_eq,PiLp.sub_apply]
  rw [world,world,xyz2]
  change (x+side*v 0-(x+side*w 0))^2 + ‖P (p+U (o+firstTwo v))-P (p+U (o+firstTwo w))‖^2 = _
  rw [← dist_eq_norm,hP.dist_eq,dist_add_left, U.dist_map,dist_add_left,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_succ,firstTwo,Real.dist_eq,sq_abs]
  linear_combination (v 0 - w 0)^2*hs

end Shortcut.Tube
