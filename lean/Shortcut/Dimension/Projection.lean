/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! # Descending the time coordinate through a compact parametrization -/

@[expose] public section
noncomputable section
namespace Shortcut

variable {D T X : Type*} [TopologicalSpace D] [TopologicalSpace T] [TopologicalSpace X]
  [CompactSpace D] [CompactSpace T] [T2Space X]

/-- A compact surjective parametrization whose fibers determine time gives
a continuous time coordinate. Transverse parameters may coincide in a fiber. -/
theorem compact_timeProjection (F : D × T → X) (hF : Continuous F) (hsur : Function.Surjective F)
    (h : ∀ z w, F z = F w → z.2 = w.2) :
    ∃ θ : C(X,T), ∀ z, θ (F z) = z.2 := by
  classical
  have hquot := hF.isClosedMap.isQuotientMap hF hsur
  choose rep hrep using hsur
  let θ (x : X) := (rep x).2
  have hθ (z : D × T) : θ (F z) = z.2 := h _ _ (hrep (F z))
  have hcont : Continuous θ := hquot.continuous_iff.mpr
    ((show θ ∘ F = Prod.snd from funext hθ) ▸ continuous_snd)
  exact ⟨⟨θ,hcont⟩,hθ⟩

end Shortcut
