/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Chains
public import Shortcut.Dimension.NullShortcut

/-! # The universal Hausdorff two-null threshold for both shortcut costs -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set MeasureTheory
open scoped ENNReal

/-- On a compact connected Hausdorff two-null metric set, every
positive-mesh subcontinuum-chain cost vanishes, as does the intrinsic
shortcut distance. In a geodesic ambient space the outside-length
shortcut distance also vanishes. -/
theorem hausdorff_two_null_threshold {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hc : IsCompact K) (hn : IsConnected K) (hz : μH[2] K = 0) (p q : K) :
    (∀ e : ℝ, 0 < e → subcontinuumChainDist e p q = 0) ∧
    intrinsicDist K p q = 0 ∧ (HasGeodesics X → shortcutDist K p q = 0) :=
  ⟨fun _ he => subcontinuumChainDist_zero_of_hausdorff_two_null hc hn hz p q he,
    intrinsicDist_zero_of_hausdorff_two_null hc hn hz p.property q.property,
    fun geo => shortcutDist_zero_of_hausdorff_two_null geo hc hn hz p.property q.property⟩

end Shortcut
