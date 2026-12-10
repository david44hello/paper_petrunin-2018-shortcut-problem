/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Chords

/-! # Shortcuts after attaching a closed set on the starting side -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- Fill the beginning of a trace with the value at t. The surviving gaps
inject into the old ones, with exactly the same endpoint charges. -/
theorem ChordTrace.tail {K S : Set X} {p q : X} (a : ChordTrace S p q) {t : ℝ}
    (ht : t ∈ a.times.carrier) (tail : ∀ u ∈ a.times.carrier, t ≤ u → a.value u ∈ K) :
    ∃ b : ChordTrace K (a.value t) q, chordSum b.times.carrier b.value ≤ chordSum a.times.carrier a.value := by
  let C := a.times
  have ti := C.subset_time ht
  let D : TimeTrace := {
    carrier := Icc 0 t ∪ C.carrier
    closed := isClosed_Icc.union C.closed
    subset_time := union_subset (Icc_subset_Icc_right ti.2) C.subset_time
    zero_mem := Or.inr C.zero_mem
    one_mem := Or.inr C.one_mem }
  have mt : MapsTo (fun u => max t u) D.carrier C.carrier := by
    intro u hu
    change max t u ∈ C.carrier
    rcases le_total u t with e|e
    · rwa [max_eq_left e]
    · rw [max_eq_right e]
      exact hu.elim (fun H => (le_antisymm H.2 e).symm ▸ ht) id
  let b : ChordTrace K (a.value t) q := {
    times := D
    value := fun u => a.value (max t u)
    continuous := a.continuous.comp (continuous_const.max continuous_id).continuousOn mt
    maps := fun u hu => tail _ (mt hu) (le_max_left ..)
    start := by simp [max_eq_left ti.1]
    finish := by simpa [max_eq_right ti.2] using a.finish }
  have after (g : Gap D.carrier) : t ≤ g.val.1 := by
    by_contra! h
    let u := (g.val.1+min t g.val.2)/2
    have hmin : g.val.1 < min t g.val.2 := lt_min h g.property.2.2.1
    have hl : g.val.1 < u := by dsimp [u]; linarith
    have hr : u < min t g.val.2 := by dsimp [u]; linarith
    exact Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨hl,hr.trans_le (min_le_right ..)⟩
      (Or.inl ⟨g.property.1.1.trans hl.le,hr.le.trans (min_le_left ..)⟩)
  have old {u : ℝ} (hu : u ∈ D.carrier) (h : t ≤ u) : u ∈ C.carrier := by
    simpa only [max_eq_right h] using mt hu
  let orig (g : Gap D.carrier) : Gap C.carrier :=
    ⟨g.val, g.property.1,g.property.2.1,g.property.2.2.1,
      Or.inl (old (D.gap_ends g).1 (after g)),
      Or.inl (old (D.gap_ends g).2 ((after g).trans g.property.2.2.1.le)),
      g.property.2.2.2.2.2.mono_right (fun _ hx => Or.inr hx)⟩
  have eqc (g : Gap D.carrier) : edist (b.value g.val.1) (b.value g.val.2) =
      edist (a.value (orig g).val.1) (a.value (orig g).val.2) := by
    simp [b,orig,max_eq_right (after g),max_eq_right ((after g).trans g.property.2.2.1.le)]
  refine ⟨b,?_⟩
  unfold chordSum
  refine (tsum_congr eqc).le.trans ?_
  have inj : Function.Injective orig := fun _ _ h => Subtype.ext (congrArg (fun i : Gap C.carrier => i.val) h)
  exact ENNReal.tsum_comp_le_tsum_of_injective inj
    (fun g : Gap C.carrier => edist (a.value g.val.1) (a.value g.val.2))

/-- A trace from an attached set to a target point of K has a final subtrace
in K. Its first point lies within one original gap charge of the attachment. -/
theorem tail_after_attachment {K A : Set X} (hK : IsClosed K) (hA : IsClosed A)
    {p q : X} (hp : p ∈ A) (hq : q ∈ K) (a : ChordTrace (K ∪ A) p q) :
    ∃ x ∈ A, ∃ y ∈ K, edist x y ≤ chordSum a.times.carrier a.value ∧
      intrinsicDist K y q ≤ chordSum a.times.carrier a.value := by
  let C := a.times
  have hc := isCompact_Icc.of_isClosed_subset C.closed C.subset_time
  have closedA := a.continuous.preimage_isClosed_of_isClosed C.closed hA
  have closedK := a.continuous.preimage_isClosed_of_isClosed C.closed hK
  obtain ⟨s,hs⟩ := (hc.of_isClosed_subset closedA inter_subset_left).exists_isGreatest
    (show (C.carrier ∩ a.value ⁻¹' A).Nonempty from ⟨0,C.zero_mem,by change a.value 0 ∈ A; rwa [a.start]⟩)
  let S := (C.carrier ∩ a.value ⁻¹' K) ∩ Ici s
  have hs1 := (C.subset_time hs.1.1).2
  obtain ⟨t,ht⟩ := (hc.of_isClosed_subset (closedK.inter isClosed_Ici)
    (inter_subset_left.trans inter_subset_left)).exists_isLeast
    (show S.Nonempty from ⟨1,⟨C.one_mem,by change a.value 1 ∈ K; rwa [a.finish]⟩,hs1⟩)
  have after : ∀ u ∈ C.carrier, t ≤ u → a.value u ∈ K := by
    intro u hu tu
    rcases tu.eq_or_lt with rfl|tu
    · exact ht.1.1.2
    · exact (a.maps hu).resolve_right (fun h => (ht.1.2.trans_lt tu).not_ge (hs.2 ⟨hu,h⟩))
  obtain ⟨b,hb⟩ := a.tail ht.1.1.1 after
  refine ⟨_,hs.1.2,_,ht.1.1.2,?_,
    (iInf_le (fun c : ChordTrace K (a.value t) q => chordSum c.times.carrier c.value) b).trans hb⟩
  rcases ht.1.2.eq_or_lt with eq|lt
  · rw [eq,edist_self]; exact bot_le
  let g : Gap C.carrier := ⟨(s,t),C.subset_time hs.1.1,C.subset_time ht.1.1.1,lt,
    Or.inl hs.1.1,Or.inl ht.1.1.1, by
      apply Set.disjoint_left.mpr
      intro u hu hc'
      rcases a.maps hc' with h|h
      · exact hu.2.not_ge (ht.2 ⟨⟨hc',h⟩,hu.1.le⟩)
      · exact hu.1.not_ge (hs.2 ⟨hc',h⟩)⟩
  exact ENNReal.le_tsum (f := fun i : Gap C.carrier => edist (a.value i.val.1) (a.value i.val.2)) g

/-- Lower bounds from all nearby starting points survive the attachment. -/
theorem shortcutDist_union_lower {K A : Set X} (hK : IsClosed K) (hA : IsClosed A)
    {p q : X} (hp : p ∈ A) (hq : q ∈ K) {ε : ℝ≥0∞}
    (lower : ∀ x ∈ A, ∀ y ∈ K, edist x y < ε → ε ≤ intrinsicDist K y q) :
    ε ≤ shortcutDist (K ∪ A) p q := by
  apply le_trans _ (intrinsicDist_le_shortcutDist (hK.union hA) (Or.inr hp) (Or.inl hq))
  apply le_iInf
  intro a
  by_contra! h
  obtain ⟨x,hx,y,hy,hd,ht⟩ := tail_after_attachment hK hA hp hq a
  exact h.not_ge ((lower x hx y hy (hd.trans_lt h)).trans ht)

end Shortcut
