/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.EuclideanConclusion
public import Shortcut.Tube.FrameGeometry

/-! # Consequences of arclength realization for the explicit recursive witness -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

/-- Each regime uses the existing stage paths in their original normalized
time. The frames reproduce every normal offset of those paths. -/
def Realized (g : Regime) := (k : ℕ) → FramedRun (radius g k) (stagePath g k)

theorem fixed_realized (F : Realized .fixed) :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/1000000000) ≤ shortcutDist K p q ∧
        ∀ k (γ : Curve (zeroPad k p) (zeroPad k q)),
          ENNReal.ofReal (5/1000000000) ≤ outsideLength (zeroPad k '' K) γ.val := by
  obtain ⟨hc,hn,hK,_⟩ := explicit_nested_limit .fixed
  exact ⟨limitSet .fixed,hc,hn,hK,fixed_all_ambient (fun k => separation_of_framing .fixed (k+1) (F (k+1)))⟩

theorem varying_realized (F : Realized .varying) :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/2000000000) ≤ shortcutDist K p q ∧
        dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2 ∧
        ∀ (k : ℕ) (d : ℝ), 2 ≤ d → d ≤ (3+k : ℕ) →
          ∃ A : Set (Space (3+k)), IsCompact A ∧ IsConnected A ∧ A ⊆ cube ∧
            (∀ z ∈ A, z ((0 : Fin 3).castAdd k) ≤ 1/20) ∧ zeroPad k p ∈ A ∧
            dimH A = ENNReal.ofReal d ∧ IsCompact (zeroPad k '' K ∪ A) ∧ IsConnected (zeroPad k '' K ∪ A) ∧
            zeroPad k '' K ∪ A ⊆ cube ∧ dimH (zeroPad k '' K ∪ A) = ENNReal.ofReal d ∧
            ENNReal.ofReal (5/2000000000) ≤ shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q) := by
  obtain ⟨hc,hn,hK,_⟩ := explicit_nested_limit .varying
  exact ⟨limitSet .varying,hc,hn,hK,varying_all_dimensions (fun k => separation_of_framing .varying (k+1) (F (k+1)))⟩

end Shortcut.Tube
