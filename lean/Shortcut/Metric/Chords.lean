/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Gaps

/-! # Restricting an arbitrary continuous shortcut to its closed time trace -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

structure ChordTrace (K : Set X) (p q : X) where
  times : TimeTrace
  value : ℝ → X
  continuous : ContinuousOn value times.carrier
  maps : MapsTo value times.carrier K
  start : value 0 = p
  finish : value 1 = q

def intrinsicDist (K : Set X) (p q : X) : ℝ≥0∞ :=
  ⨅ a : ChordTrace K p q, chordSum a.times.carrier a.value

theorem chord_le_variation (C : Set ℝ) (γ : ℝ → X) (g : Gap C) :
    edist (γ g.val.1) (γ g.val.2) ≤ eVariationOn γ (Icc g.val.1 g.val.2) :=
  eVariationOn.edist_le γ (left_mem_Icc.mpr g.property.2.2.1.le)
    (right_mem_Icc.mpr g.property.2.2.1.le)

theorem chordSum_le_outsideLength (K : Set X) (γ : ℝ → X) :
    chordSum (traceTimes K γ) γ ≤ outsideLength K γ :=
  ENNReal.tsum_le_tsum fun g => chord_le_variation _ _ g

def restrictToTrace {K : Set X} (hK : IsClosed K) {p q : X} (hp : p ∈ K) (hq : q ∈ K)
    (γ : Curve p q) : ChordTrace K p q where
  times :=
    { carrier := traceTimes K γ.val
      closed := γ.property.1.preimage_isClosed_of_isClosed isClosed_Icc hK
      subset_time := inter_subset_left
      zero_mem := ⟨⟨le_rfl,zero_le_one⟩,by change γ.val 0 ∈ K; rwa [γ.property.2.1]⟩
      one_mem := ⟨⟨zero_le_one,le_rfl⟩,by change γ.val 1 ∈ K; rwa [γ.property.2.2]⟩ }
  value := γ.val
  continuous := γ.property.1.mono inter_subset_left
  maps := fun _ h => h.2
  start := γ.property.2.1
  finish := γ.property.2.2

theorem intrinsicDist_le_shortcutDist {K : Set X} (hK : IsClosed K) {p q : X}
    (hp : p ∈ K) (hq : q ∈ K) : intrinsicDist K p q ≤ shortcutDist K p q := by
  apply le_iInf
  intro γ
  exact (iInf_le (fun a : ChordTrace K p q => chordSum a.times.carrier a.value)
    (restrictToTrace hK hp hq γ)).trans (chordSum_le_outsideLength K γ.val)

/-- A contraction of the marked sets contracts the chord cost. It only needs
to be Lipschitz on the marked set itself. -/
theorem intrinsicDist_map_le {K : Set X} {L : Set Y} {p q : X} (f : X → Y)
    (hf : LipschitzOnWith 1 f K) (hmap : MapsTo f K L) :
    intrinsicDist L (f p) (f q) ≤ intrinsicDist K p q := by
  apply le_iInf
  intro a
  let b : ChordTrace L (f p) (f q) :=
    ⟨a.times, f ∘ a.value, hf.continuousOn.comp a.continuous a.maps, hmap.comp a.maps,
      congrArg f a.start, congrArg f a.finish⟩
  refine (iInf_le (fun b : ChordTrace L (f p) (f q) => chordSum b.times.carrier b.value) b).trans ?_
  apply ENNReal.tsum_le_tsum
  intro g
  have he := a.times.gap_ends g
  simpa [b] using hf (a.maps he.1) (a.maps he.2)

end Shortcut
