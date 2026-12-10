/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Refine
public import Shortcut.Metric.Geodesic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A limiting chord trace from nested labelled subdivisions -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology

theorem TimeTrace.total_gap_length_le_one (C : TimeTrace) :
    (∑' g : Gap C.carrier, ENNReal.ofReal (g.val.2-g.val.1)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let J (i : S) := Ioo i.val.val.1 i.val.val.2
  have disj : Pairwise fun i j : S => Disjoint (J i) (J j) := by
    intro i j h
    exact C.disjoint_gap_interiors (fun e => h (Subtype.ext e))
  have sub : (⋃ i : S, J i) ⊆ Icc 0 1 := by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨i.val.property.1.1.trans hi.1.le,hi.2.le.trans i.val.property.2.1.2⟩
  have h := measure_mono (μ := volume) sub
  rw [measure_iUnion disj (fun _ => measurableSet_Ioo),tsum_fintype,Real.volume_Icc] at h
  rw [← Finset.sum_attach]
  simpa only [Finset.attach_eq_univ,J,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one] using h

namespace Banakh
variable {X : Type*} [MetricSpace X]

/-- Let the spatial mesh tend to zero. The intersection of the compact graphs
is single-valued over its projection. Every permanent pin remains on this
closed time trace, so every complementary gap obeys the same jump budget. -/
theorem trace_of_partitions {K : Set X} {p q : X} {B : ℝ} (hB : 0 ≤ B)
    (P : ℕ → Partition X) (ok : ∀ k, (P k).valid B)
    (refines : ∀ k, Refines (P (k+1)) (P k))
    (mesh : ∀ k, (P (k+1)).mesh ((1/2 : ℝ)^k))
    (start : (P 0).first = (0,p)) (finish : (P 0).last = (1,q))
    (inside : ∀ z ∈ (P 0).graph, z.2 ∈ K) :
    ∃ a : ChordTrace K p q, chordSum a.times.carrier a.value ≤ ENNReal.ofReal B := by
  classical
  let G := ⋂ k, (P k).graph
  have nest : Antitone (fun k => (P k).graph) := antitone_nat_of_succ_le (fun k => (refines k).2.2.1)
  have grow : Monotone (fun k => (P k).pins) := monotone_nat_of_le_succ (fun k => (refines k).2.2.2)
  have pin (k) {z} (hz : z ∈ (P k).pins) : z ∈ G := by
    apply mem_iInter.mpr
    intro j
    rcases le_total k j with h|h
    · exact (P j).pins_in_graph (grow h hz)
    · exact nest h ((P k).pins_in_graph hz)
  have all {z : ℝ × X} (hz : z ∈ G) (k : ℕ) := mem_iInter.mp hz k
  have hGc : IsCompact G := (P 0).compact_graph.of_isClosed_subset
    (isClosed_iInter fun k => (P k).compact_graph.isClosed) (iInter_subset _ 0)
  have tends : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have single {z w : ℝ × X} (hz : z ∈ G) (hw : w ∈ G) (h : z.1 = w.1) : z.2 = w.2 := by
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds tends
      (fun k => Partition.fiber_dist (ok (k+1)) (mesh k) (all hz _) (all hw _) h))
  let C := Prod.fst '' G
  have hC : IsCompact C := hGc.image continuous_fst
  have select (t : C) : ∃ x : X, (t.val,x) ∈ G := by
    obtain ⟨⟨s,x⟩,hx,hs⟩ := t.property
    exact ⟨x,hs ▸ hx⟩
  let σ (t : ℝ) : X := if h : t ∈ C then (select ⟨t,h⟩).choose else p
  have graphσ {t} (ht : t ∈ C) : (t,σ t) ∈ G := by
    simpa only [σ,dite_eq_left ht] using (select ⟨t,ht⟩).choose_spec
  have eval {z} (hz : z ∈ G) : σ z.1 = z.2 :=
    single (graphσ (mem_image_of_mem Prod.fst hz)) hz rfl
  have continuous : ContinuousOn σ C := by
    let _ : CompactSpace G := isCompact_iff_compactSpace.mp hGc
    let f (z : G) : C := ⟨z.val.1,mem_image_of_mem Prod.fst z.property⟩
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have sur : Function.Surjective f := by
      intro t
      exact ⟨⟨(t.val,σ t.val), graphσ t.property⟩,Subtype.ext rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hf.isClosedMap.isQuotientMap hf sur).continuous_iff.mpr
    exact (continuous_snd.comp continuous_subtype_val).congr (fun z => (eval z.property).symm)
  have left : (0,p) ∈ G := start ▸ pin 0 (P 0).first_pin
  have right : (1,q) ∈ G := finish ▸ pin 0 (P 0).last_pin
  let T : TimeTrace := {
    carrier := C
    closed := hC.isClosed
    subset_time := by
      rintro _ ⟨z,hz,rfl⟩
      simpa only [time,start,finish] using Partition.times (ok 0) (all hz 0)
    zero_mem := mem_image_of_mem Prod.fst left
    one_mem := mem_image_of_mem Prod.fst right }
  let a : ChordTrace K p q := ⟨T,σ,continuous,fun _ ht => inside _ (all (graphσ ht) 0),eval left,eval right⟩
  refine ⟨a,?_⟩
  have chord (g : Gap T.carrier) :
      dist (σ g.val.1) (σ g.val.2) ≤ B*(g.val.2-g.val.1) := by
    obtain ⟨hl,hr⟩ := T.gap_ends g
    have hb (k : ℕ) := Partition.gap_dist (ok (k+1)) (mesh k) hB (by positivity)
      (all (graphσ hl) _) (all (graphσ hr) _) g.property.2.2.1.le
      (fun z hz ht => Set.disjoint_left.mp g.property.2.2.2.2.2 ht
        (mem_image_of_mem Prod.fst (pin _ hz)))
    have lim := (tendsto_const_nhds (x := (2:ℝ))).mul tends
    have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (lim.add (tendsto_const_nhds (x := B*(g.val.2-g.val.1)))) hb
    simpa using hh
  change (∑' g : Gap T.carrier, edist (σ g.val.1) (σ g.val.2)) ≤ _
  calc
    _ ≤ ∑' g : Gap T.carrier, ENNReal.ofReal B * ENNReal.ofReal (g.val.2-g.val.1) := by
      apply ENNReal.tsum_le_tsum
      intro g
      rw [edist_dist,← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (chord g)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left T.total_gap_length_le_one
        (show 0 ≤ ENNReal.ofReal B from bot_le)

end Banakh
end Shortcut
