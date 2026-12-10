/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Bishop
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Rigid placement and transverse coordinates of a framed piece -/

@[expose] public section
noncomputable section
namespace Shortcut.BishopFrame
open Set
open scoped RealInnerProductSpace

variable {L R : ℝ}

def moveNormal (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (V : Space 2 ≃ₗᵢ[ℝ] Space 2) :
    (Space 2 →L[ℝ] Space 3) →L[ℝ] (Space 2 →L[ℝ] Space 3) :=
  (ContinuousLinearMap.compL ℝ _ _ _ U.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip V.toContinuousLinearEquiv.toContinuousLinearMap)

theorem moveNormal_apply (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (V : Space 2 ≃ₗᵢ[ℝ] Space 2)
    (N : Space 2 →L[ℝ] Space 3) (v : Space 2) : moveNormal U V N v = U (N (V v)) := rfl

/-- Place a framed line or circular arc by a Euclidean rigid motion.
A separate isometry changes the two transverse coordinates at the entry port. -/
def place (F : BishopFrame L R) (b : Space 3) (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (V : Space 2 ≃ₗᵢ[ℝ] Space 2) : BishopFrame L R where
  center := fun s => b + U (F.center s)
  tangent := fun s => U (F.tangent s)
  normal := fun s => moveNormal U V (F.normal s)
  curvature := fun s => V.symm (F.curvature s)
  center_deriv := by
    intro s hs
    exact (U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (F.center_deriv s hs)).const_add b
  tangent_cont := U.continuous.comp_continuousOn F.tangent_cont
  normal_cont := (moveNormal U V).continuous.comp_continuousOn F.normal_cont
  unit := fun s hs => (U.norm_map _).trans (F.unit s hs)
  isometry := by
    intro s hs v
    rw [moveNormal_apply,U.norm_map,F.isometry s hs,V.norm_map]
  orthogonal := by
    intro s hs v
    rw [moveNormal_apply,U.inner_map_map,F.orthogonal s hs]
  spans_normal := by
    intro s hs x hx
    have h₀ : ⟪U.symm x,F.tangent s⟫ = 0 := by rwa [← U.inner_map_map, U.apply_symm_apply]
    obtain ⟨v,hv⟩ := F.spans_normal s hs _ h₀
    exact ⟨V.symm v,by rw [moveNormal_apply,V.apply_symm_apply,hv,U.apply_symm_apply]⟩
  tangent_right := by
    intro s hs
    rw [moveNormal_apply,V.apply_symm_apply]
    exact U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
      (F.tangent_right s hs)
  normal_right := by
    intro s hs
    have hn := (moveNormal U V).hasFDerivAt.comp_hasDerivWithinAt s (F.normal_right s hs)
    apply hn.congr_deriv
    ext v
    have hi : ⟪V.symm (F.curvature s),v⟫ = ⟪F.curvature s,V v⟫ := by
      rw [← V.inner_map_map, V.apply_symm_apply]
    simp [moveNormal_apply,innerSL_apply_apply,hi]
  curvature_bound := fun s hs => (V.symm.norm_map _).le.trans (F.curvature_bound s hs)

theorem place_tubeMap (F : BishopFrame L R) (b : Space 3) (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (V : Space 2 ≃ₗᵢ[ℝ] Space 2) (s : ℝ) (v : Space 2) :
    (F.place b U V).tubeMap s v = b + U (F.tubeMap s (V v)) := by
  change (b + U (F.center s)) + U (F.normal s (V v)) = b + U (F.center s + F.normal s (V v))
  rw [map_add,add_assoc]

end Shortcut.BishopFrame
