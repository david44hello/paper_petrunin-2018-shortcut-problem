/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Realization
public import Shortcut.Tube.OriginFrame
public import Shortcut.Tube.SweepFrame

/-! # Petrunin's shortcut problem in Euclidean spaces -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal

/-- The explicit recursively routed family carries a genuine arclength
frame on each stage of both parameter schedules. -/
def Tube.realizedStages (g : Tube.Regime) : Tube.Realized g :=
  fun k => (Tube.stageFrames_of_bendFrames g (fun O => O.frames) k).forward.run

/-- Each closed stage is homeomorphic to its closed parameter cylinder,
and its arclength center is C¹ with Lipschitz derivative. -/
theorem Tube.regularity_of_stages (g : Tube.Regime) (k : ℕ) :
    let F := Tube.realizedStages g k
    ContDiffOn ℝ 1 F.frame.center (Icc 0 F.length) ∧
      (∃ c, LipschitzOnWith c (derivWithin F.frame.center (Icc 0 F.length)) (Icc 0 F.length)) ∧
      (fun z : ℝ × Space 2 => F.frame.tubeMap z.1 z.2) '' (Tube.diskDomain F) = Tube.stageTube g k ∧
      Nonempty ((Tube.diskDomain F) ≃ₜ Tube.stageTube g k) := by
  let F := Tube.realizedStages g k
  exact ⟨(Tube.center_regular F).1,⟨_,(Tube.center_regular F).2⟩,Tube.tubeMap_image F,⟨Tube.diskHomeomorph F⟩⟩

/-- The same three-dimensional continuum obstructs every continuous route
between its two opposite-face points in each ambient dimension 3 + k. -/
theorem euclidean_shortcut_counterexample :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/1000000000) ≤ shortcutDist K p q ∧
        ∀ k (γ : Curve (zeroPad k p) (zeroPad k q)),
          ENNReal.ofReal (5/1000000000) ≤ outsideLength (zeroPad k '' K) γ.val :=
  Tube.fixed_realized (Tube.realizedStages .fixed)

/-- At the critical dimension all three dimensions agree. In every higher
ambient space an attachment confined to the left slab realizes each
prescribed Hausdorff dimension and preserves the same lower bound. -/
theorem critical_dimension_shortcut_counterexample :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/2000000000) ≤ shortcutDist K p q ∧
        dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2 ∧
        ∀ (k : ℕ) (d : ℝ), 2 ≤ d → d ≤ (3+k : ℕ) →
          ∃ A : Set (Space (3+k)), IsCompact A ∧ IsConnected A ∧ A ⊆ cube ∧
            (∀ z ∈ A, z ((0 : Fin 3).castAdd k) ≤ 1/20) ∧ zeroPad k p ∈ A ∧
            dimH A = ENNReal.ofReal d ∧ IsCompact (zeroPad k '' K ∪ A) ∧ IsConnected (zeroPad k '' K ∪ A) ∧
            zeroPad k '' K ∪ A ⊆ cube ∧ dimH (zeroPad k '' K ∪ A) = ENNReal.ofReal d ∧
            ENNReal.ofReal (5/2000000000) ≤ shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q) :=
  Tube.varying_realized (Tube.realizedStages .varying)

end Shortcut
