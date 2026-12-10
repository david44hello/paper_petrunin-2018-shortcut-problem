/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tree.Crossings
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Global chord budget, child survival and the shortcut lower bound -/

@[expose] public section
noncomputable section
namespace Shortcut.Tree
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoEMetricSpace X]

/-- Distinct large gaps spend distinct summands of the actual chord sum. -/
theorem gap_budget {C : Set ℝ} {σ : ℝ → X} {r ε : ℝ≥0∞} {N : ℕ}
    (hsmall : chordSum C σ < ε) (hscale : ε ≤ N * r)
    {ι : Type*} [Fintype ι] (g : ι → Gap C) (hg : Function.Injective g)
    (hbig : ∀ i, r ≤ edist (σ (g i).val.1) (σ (g i).val.2)) : Fintype.card ι < N := by
  by_contra! hn
  apply hsmall.not_ge
  calc
    ε ≤ (N : ℝ≥0∞) * r := hscale
    _ ≤ (Fintype.card ι : ℝ≥0∞) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) bot_le
    _ = ∑' _ : ι, r := by simp
    _ ≤ ∑' i : ι, edist (σ (g i).val.1) (σ (g i).val.2) := ENNReal.tsum_le_tsum hbig
    _ ≤ chordSum C σ := ENNReal.tsum_comp_le_tsum_of_injective hg (fun z : Gap C => edist (σ z.val.1) (σ z.val.2))

/-- A finite family of ordered-time crossings with disjoint interiors. -/
structure Family (C : Set ℝ) (σ : ℝ → X) (height : X → ℝ) (l h : ℝ) (r : ℝ≥0∞) where
  Index : Type
  [fin : Fintype Index]
  box : Index → Segment
  left_mem (i) : (box i).1 ∈ C
  right_mem (i) : (box i).2 ∈ C
  lt_ends (i) : (box i).1 < (box i).2
  sep {i j} : i ≠ j → Apart (box i) (box j)
  crosses (i) : Across l h (height (σ (box i).1)) (height (σ (box i).2))
  clean (i) : Clean C σ r (box i)

attribute [instance] Family.fin

/-- Refine every parent, then charge each rejected candidate to a different gap. -/
theorem refine_family {C : Set ℝ} {σ : ℝ → X} {K : Set X} {height : X → ℝ}
    {l h l' h' : ℝ} {r r' ε : ℝ≥0∞} {N B : ℕ}
    (F : Family C σ height l h r) (hc : IsClosed C) (ht : C ⊆ time)
    (hs : ContinuousOn σ C) (hk : MapsTo σ C K)
    (stage : StageCuts K height l h l' h' r B) (hr : 0 < r) (width : l' < h')
    (hsmall : chordSum C σ < ε) (hscale : ε ≤ N * r') :
    ∃ G : Family C σ height l' h' r',
      Fintype.card F.Index * B < Fintype.card G.Index + N ∧
      ∀ j, ∃ i, Inside (G.box j) (F.box i) := by
  classical
  choose J spec ord using fun i => children_of_cuts stage hr width hc ht hs hk (F.box i)
    (F.left_mem i) (F.right_mem i) (F.lt_ends i).le (F.crosses i) (F.clean i)
  let box (ij : F.Index × Fin B) := J ij.1 ij.2
  have apart {a b : F.Index × Fin B} (hne : a ≠ b) : Apart (box a) (box b) := by
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    by_cases hij : i = j
    · subst j
      rcases lt_or_gt_of_ne (show u ≠ v by rintro rfl; exact hne rfl) with h|h
      · exact Or.inl (ord i u v h)
      · exact Or.inr (ord i v u h)
    · rcases F.sep hij with h|h
      · exact Or.inl ((spec i u).1.2.trans (h.trans (spec j v).1.1))
      · exact Or.inr ((spec j v).1.2.trans (h.trans (spec i u).1.1))
  let ok (a : F.Index × Fin B) := Clean C σ r' (box a)
  let Bad := {a // ¬ ok a}
  have reject (a : Bad) : ∃ g : Gap C, Inside g.val (box a.val) ∧
      r' ≤ edist (σ g.val.1) (σ g.val.2) := by
    have hh := a.property
    simpa [ok,Clean,not_forall] using hh
  choose g gin gbig using reject
  have inj : Function.Injective g := by
    intro a b eq
    by_contra h
    have ha := gin a
    have hb := gin b
    rw [← eq] at hb
    have hlt := (g a).property.2.2.1
    rcases apart (fun e => h (Subtype.ext e)) with hsep|hsep
    · exact hlt.not_ge (ha.2.trans (hsep.trans hb.1))
    · exact hlt.not_ge (hb.2.trans (hsep.trans ha.1))
  have budget := gap_budget hsmall hscale g inj gbig
  let G : Family C σ height l' h' r' := {
    Index := {a // ok a}
    box := fun a => box a.val
    left_mem := fun a => (spec _ _).2.1
    right_mem := fun a => (spec _ _).2.2.1
    lt_ends := fun a => (spec _ _).2.2.2.1
    sep := fun h => apart (fun e => h (Subtype.ext e))
    crosses := fun a => (spec _ _).2.2.2.2
    clean := fun a => a.property }
  refine ⟨G, ?_, fun a => ⟨a.val.1,(spec _ _).1⟩⟩
  have count := Fintype.card_subtype_compl ok
  have hle := Fintype.card_subtype_le ok
  change Fintype.card {a // ¬ok a} < N at budget
  change _ < Fintype.card {a // ok a} + N
  rw [Fintype.card_prod, Fintype.card_fin] at count hle
  omega

/-- All disjoint time crossings of a fixed positive width share one finite packing budget. -/
theorem packing_bound {C : Set ℝ} (ht : C ⊆ time) {f : ℝ → ℝ}
    (hf : UniformContinuousOn f C) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} [Fintype ι] (I : ι → Segment),
      (∀ i, (I i).1 ∈ C ∧ (I i).2 ∈ C ∧ (I i).1 ≤ (I i).2) →
      (∀ i j, i ≠ j → Apart (I i) (I j)) →
      (∀ i, η ≤ |f (I i).2 - f (I i).1|) → (Fintype.card ι : ℝ) * δ ≤ 1 := by
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuousOn_iff.mp hf η hη
  refine ⟨δ,hδ,?_⟩
  intro ι _ I ends apart jump
  have len (i : ι) : δ ≤ (I i).2 - (I i).1 := by
    by_contra! hh
    have h := hm _ (ends i).2.1 _ (ends i).1 (by rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ends i).2.2)])
    exact (jump i).not_gt h
  let V (i : ι) := Ioo (I i).1 (I i).2
  have disj : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hi hj
    rcases apart i j hij with h|h
    · exact hi.2.not_ge (h.trans hj.1.le)
    · exact hj.2.not_ge (h.trans hi.1.le)
  have sub : (⋃ i, V i) ⊆ time := by
    rintro x ⟨_,⟨i,rfl⟩,hx⟩
    exact ⟨(ht (ends i).1).1.trans hx.1.le, hx.2.le.trans (ht (ends i).2.1).2⟩
  have hvol := measure_mono (μ := volume) sub
  rw [measure_iUnion disj (fun _ => measurableSet_Ioo), tsum_fintype] at hvol
  calc
    _ = ∑ _ : ι, δ := by simp
    _ ≤ ∑ i, ((I i).2 - (I i).1) := Finset.sum_le_sum fun i _ => len i
    _ ≤ 1 := by
      simpa [V,time,Real.volume_Ioo,Real.volume_Icc,← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => sub_nonneg.mpr (ends i).2.2)] using hvol

/-- Growing disjoint families force a positive chord cost. Each refinement can
lose fewer than `loss (k+1)` candidates to gaps with large chords. -/
theorem chord_floor_of_counts {C : Set ℝ} {σ : ℝ → X} {K : Set X} {height : X → ℝ}
    (hc : IsClosed C) (ht : C ⊆ time) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hs : ContinuousOn σ C) (hk : MapsTo σ C K) (hh : ContinuousOn height K)
    (l h : ℕ → ℝ) (r : ℕ → ℝ≥0∞) (hr : ∀ k, 0 < r k)
    (loss passes survivors : ℕ → ℕ) (root : survivors 0 ≤ 1)
    (counts : ∀ k, survivors (k+1) + loss (k+1) ≤ survivors k * passes k)
    (growth : ∀ k, k ≤ survivors k)
    (scales : ∀ k, r 0 ≤ (loss k : ℝ≥0∞) * r k)
    (start : Across (l 0) (h 0) (height (σ 0)) (height (σ 1)))
    {η : ℝ} (hη : 0 < η) (width : ∀ k, η ≤ h k - l k)
    (stage : ∀ k, StageCuts K height (l k) (h k) (l (k+1)) (h (k+1)) (r k) (passes k)) :
    r 0 ≤ chordSum C σ := by
  classical
  by_contra! small
  have families (k : ℕ) : ∃ F : Family C σ height (l k) (h k) (r k),
      survivors k ≤ Fintype.card F.Index := by
    induction k with
    | zero =>
      let F : Family C σ height (l 0) (h 0) (r 0) := {
        Index := Unit
        box := fun _ => (0,1)
        left_mem := fun _ => h0
        right_mem := fun _ => h1
        lt_ends := fun _ => zero_lt_one
        sep := fun ne => False.elim (ne (Subsingleton.elim _ _))
        crosses := fun _ => start
        clean := fun _ g _ => (ENNReal.le_tsum g).trans_lt small }
      exact ⟨F,by simpa [F] using root⟩
    | succ k ih =>
      obtain ⟨F,hF⟩ := ih
      obtain ⟨G,hG,_⟩ := refine_family F hc ht hs hk (stage k) (hr k)
        (by linarith [width (k+1)]) small (scales (k+1))
      refine ⟨G,?_⟩
      have bound := (counts k).trans (Nat.mul_le_mul_right (passes k) hF)
      omega
  have hcomp := isCompact_Icc.of_isClosed_subset hc ht
  obtain ⟨δ,hδ,pack⟩ := packing_bound ht (hcomp.uniformContinuousOn_of_continuous
    (hh.comp hs hk)) hη
  obtain ⟨k,hkpow⟩ := exists_nat_gt (1 / δ)
  obtain ⟨F,hF⟩ := families k
  have hb := pack F.box (fun i => ⟨F.left_mem i,F.right_mem i,(F.lt_ends i).le⟩)
    (fun _ _ ne => F.sep ne) (fun i => by
      change η ≤ |height (σ (F.box i).2) - height (σ (F.box i).1)|
      rcases F.crosses i with c|c
      · exact (by linarith [width k,c.1,c.2] : η ≤ _).trans (le_abs_self _)
      · exact (by linarith [width k,c.1,c.2] : η ≤ -(_ - _)).trans (neg_le_abs _))
  have hkcard : k ≤ Fintype.card F.Index :=
    (growth k).trans hF
  exact ((div_lt_iff₀ hδ).mp hkpow).not_ge
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkcard) hδ.le).trans hb)

/-- The fixed branching arithmetic at depth `k` (the paper's level `k+1`).
Only actual projection cuts and short-chord separation enter the geometric premise. -/
theorem chord_floor {C : Set ℝ} {σ : ℝ → X} {K : Set X} {height : X → ℝ}
    (hc : IsClosed C) (ht : C ⊆ time) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hs : ContinuousOn σ C) (hk : MapsTo σ C K) (hh : ContinuousOn height K)
    (l h : ℕ → ℝ) (r : ℕ → ℝ≥0∞) (hr : ∀ k, 0 < r k)
    (scales : ∀ k, r 0 ≤ ((100000 ^ k : ℕ) : ℝ≥0∞) * r k)
    (start : Across (l 0) (h 0) (height (σ 0)) (height (σ 1)))
    {η : ℝ} (hη : 0 < η) (width : ∀ k, η ≤ h k - l k)
    (stage : ∀ k, StageCuts K height (l k) (h k) (l (k+1)) (h (k+1)) (r k) 500001) :
    r 0 ≤ chordSum C σ := by
  apply chord_floor_of_counts hc ht h0 h1 hs hk hh l h r hr (fun k => 100000^k)
    (fun _ => 500001) (fun k => 200000^k) (by simp) _ _ scales start hη width stage
  · intro k
    have h : (100000:ℕ)^k ≤ 200000^k := Nat.pow_le_pow_left (by decide) k
    simp only [pow_succ]
    omega
  · intro k
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 200000) k)

end Shortcut.Tree
