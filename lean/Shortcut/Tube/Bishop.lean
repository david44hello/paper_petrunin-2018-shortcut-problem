/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Bishop normal coordinates for a piecewise smooth unit-speed arc -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped RealInnerProductSpace

/-- The columns of N are a parallel orthonormal normal frame. Right derivatives
at joins allow the curvature to jump between straight and circular pieces. -/
structure BishopFrame (L R : ℝ) where
  center : ℝ → Space 3
  tangent : ℝ → Space 3
  normal : ℝ → Space 2 →L[ℝ] Space 3
  curvature : ℝ → Space 2
  center_deriv : ∀ s ∈ Icc 0 L, HasDerivAt center (tangent s) s
  tangent_cont : ContinuousOn tangent (Icc 0 L)
  normal_cont : ContinuousOn normal (Icc 0 L)
  unit : ∀ s ∈ Icc 0 L, ‖tangent s‖ = 1
  isometry : ∀ s ∈ Icc 0 L, ∀ v, ‖normal s v‖ = ‖v‖
  orthogonal : ∀ s ∈ Icc 0 L, ∀ v, ⟪tangent s, normal s v⟫ = 0
  spans_normal : ∀ s ∈ Icc 0 L, ∀ x, ⟪x, tangent s⟫ = 0 → ∃ v, normal s v = x
  tangent_right : ∀ s ∈ Ico 0 L, HasDerivWithinAt tangent (normal s (curvature s)) (Ici s) s
  normal_right : ∀ s ∈ Ico 0 L, HasDerivWithinAt normal
    (-((innerSL ℝ (curvature s)).smulRight (tangent s))) (Ici s) s
  curvature_bound : ∀ s ∈ Ico 0 L, ‖curvature s‖ ≤ 1 / (4 * R)

namespace BishopFrame
variable {L R : ℝ} (F : BishopFrame L R)

def tubeMap (s : ℝ) (v : Space 2) : Space 3 := F.center s + F.normal s v
def alpha (s : ℝ) (v : Space 2) : ℝ := 1 - ⟪F.curvature s, v⟫

theorem tubeMap_cont (v : Space 2) : ContinuousOn (fun s => F.tubeMap s v) (Icc 0 L) :=
  (show ContinuousOn F.center (Icc 0 L) from fun s hs => (F.center_deriv s hs).continuousAt.continuousWithinAt).add
    (F.normal_cont.clm_apply continuousOn_const)

theorem offset_right (v : Space 2) {s : ℝ} (hs : s ∈ Ico 0 L) :
    HasDerivWithinAt (fun t => F.tubeMap t v) (F.alpha s v • F.tangent s) (Ici s) s := by
  change HasDerivWithinAt (F.center + fun y => F.normal y v) _ _ _
  simpa [alpha, sub_eq_add_neg, add_smul] using!
    ((F.center_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt (s := Ici s)).add
      ((F.normal_right s hs).clm_apply (hasDerivWithinAt_const s (Ici s) v))

/-- Full differential on a smooth branch, evaluated on longitudinal and normal
velocities. The frame derivative is precisely the Bishop equation at the point. -/
theorem tubeMap_hasFDerivAt {s : ℝ} (hs : s ∈ Icc 0 L) (v k : Space 2)
    (hN : HasDerivAt F.normal (-((innerSL ℝ k).smulRight (F.tangent s))) s) :
    HasFDerivAt (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2)
      (((ContinuousLinearMap.fst ℝ ℝ (Space 2)).smulRight
        ((1 - ⟪k,v⟫) • F.tangent s)) + (F.normal s).comp (ContinuousLinearMap.snd ℝ ℝ (Space 2)))
      (s,v) := by
  have hc := (F.center_deriv s hs).hasFDerivAt.comp (s,v) (hasFDerivAt_fst (𝕜 := ℝ))
  have hn := (hN.hasFDerivAt.comp (s,v) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ))
  apply (hc.add hn).congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  simp [sub_smul, smul_sub, smul_smul, ContinuousLinearMap.comp_apply]
  module

theorem velocity_sq {s : ℝ} (hs : s ∈ Icc 0 L) (a : ℝ) (u : Space 2) :
    ‖a • F.tangent s + F.normal s u‖^2 = a^2 + ‖u‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, F.orthogonal s hs, norm_smul,
    F.unit s hs, F.isometry s hs, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem alpha_bounds (hR : 0 < R) {s : ℝ} (hs : s ∈ Ico 0 L) {v : Space 2} {c : ℝ}
    (hv : ‖v‖ ≤ c * R) :
    1 - c/4 ≤ F.alpha s v ∧ F.alpha s v ≤ 1 + c/4 := by
  have h := (abs_real_inner_le_norm (F.curvature s) v).trans
    (mul_le_mul (F.curvature_bound s hs) hv (norm_nonneg _) (by positivity))
  rw [show 1 / (4*R) * (c*R) = c/4 by field_simp] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold alpha
  constructor <;> linarith

/-- Squared singular-value estimates on the closed normal disk. -/
theorem bishop_jacobian_bounds (hR : 0 < R) {s : ℝ} (hs : s ∈ Ico 0 L)
    {v : Space 2} (hv : ‖v‖ ≤ R) (a : ℝ) (u : Space 2) :
    9/16 * a^2 + ‖u‖^2 ≤ ‖(F.alpha s v * a) • F.tangent s + F.normal s u‖^2 ∧
    ‖(F.alpha s v * a) • F.tangent s + F.normal s u‖^2 ≤ 25/16 * a^2 + ‖u‖^2 := by
  have h := F.alpha_bounds hR hs (c := 1) (by simpa using hv)
  rw [F.velocity_sq ⟨hs.1,hs.2.le⟩, mul_pow]
  constructor <;> gcongr <;> nlinarith [h.1, h.2]

end BishopFrame
end Shortcut
