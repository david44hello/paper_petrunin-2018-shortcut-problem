/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tree.Survival
public import Shortcut.Metric.Chords
public import Shortcut.Metric.Extension
public import Shortcut.Tube.Parameters
import Mathlib.Order.KonigLemma
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Fixed-parameter obstruction and nested clean crossings -/

@[expose] public section
noncomputable section
namespace Shortcut.Tree
open Set Filter
open scoped ENNReal Topology

/-- Time depth `k` corresponds to the paper's family at level `k+1`. -/
def leftWall (k : ℕ) := Tube.a k + 20 * Tube.radius .fixed k
def rightWall (k : ℕ) := Tube.b k - 20 * Tube.radius .fixed k
def bigRadius (k : ℕ) := ENNReal.ofReal (5 * Tube.radius .fixed (k+1))

private theorem scale_id (k : ℕ) :
    (100000 : ℝ)^k * (5 * Tube.radius .fixed (k+1)) = 5 * Tube.radius .fixed 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, pow_succ, Tube.radius, Tube.zoom]
    ring

theorem wall_bounds (k : ℕ) : leftWall k ≤ 3/10 ∧ 7/10 ≤ rightWall k := by
  have hc := (Tube.plane_clearance .fixed k).1
  have ha := (Tube.planes_order k).2.2.1
  have hp := Tube.radius_pos .fixed k
  unfold leftWall rightWall Tube.b
  constructor <;> linarith

/-- The explicit positive lower bound, from finite-stage projections and their
turn/separation tests. It applies to each chord trace individually. -/
theorem fixed_chord_lower_bound {X : Type*} [PseudoMetricSpace X] {K : Set X} {p q : X}
    {height : X → ℝ} (hh : ContinuousOn height K) (hp : height p = 0) (hq : height q = 1)
    (cuts : ∀ k, StageCuts K height (leftWall k) (rightWall k)
      (leftWall (k+1)) (rightWall (k+1)) (bigRadius k) 500001)
    (a : ChordTrace K p q) : ENNReal.ofReal (5 / 1000000000) ≤ chordSum a.times.carrier a.value := by
  have hr (k) : 0 < bigRadius k := ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Tube.radius_pos ..))
  have scale (k) : bigRadius 0 ≤ ((100000 ^ k : ℕ) : ℝ≥0∞) * bigRadius k := by
    have he := congrArg ENNReal.ofReal (scale_id k)
    simpa [bigRadius, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 100000^k),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 100000)] using he.ge
  have start : Across (leftWall 0) (rightWall 0) (height (a.value 0)) (height (a.value 1)) := by
    rw [a.start,a.finish,hp,hq]
    left
    norm_num [leftWall,rightWall,Tube.a, Tube.b,Tube.radius]
  have hf := chord_floor a.times.closed a.times.subset_time a.times.zero_mem a.times.one_mem
    a.continuous a.maps hh leftWall rightWall bigRadius hr scale start (η := 0.39) (by norm_num)
    (fun k => by linarith [(wall_bounds k).1,(wall_bounds k).2]) cuts
  convert hf using 1
  norm_num [bigRadius, Tube.radius, Tube.zoom]

theorem fixed_shortcut_lower_bound {X : Type*} [PseudoMetricSpace X] {K : Set X} {p q : X}
    (hK : IsClosed K) (hpK : p ∈ K) (hqK : q ∈ K) {height : X → ℝ}
    (hh : ContinuousOn height K) (hp : height p = 0) (hq : height q = 1)
    (cuts : ∀ k, StageCuts K height (leftWall k) (rightWall k)
      (leftWall (k+1)) (rightWall (k+1)) (bigRadius k) 500001) :
    ENNReal.ofReal (5 / 1000000000) ≤ shortcutDist K p q :=
  (le_iInf (fixed_chord_lower_bound hh hp hq cuts)).trans (intrinsicDist_le_shortcutDist hK hpK hqK)

/-- The endpoint guards in the axis itinerary are outside the buffered
turnaround planes; this is the numerical entry test in Section 3. -/
theorem entry_clearance (k : ℕ) :
    leftWall k + 20 * Tube.radius .fixed (k+1) ≤ Tube.a (k+1) - 10 * Tube.radius .fixed (k+1) ∧
    Tube.b (k+1) + 10 * Tube.radius .fixed (k+1) ≤ rightWall k - 20 * Tube.radius .fixed (k+1) := by
  have hc := (Tube.plane_clearance .fixed k).1
  have hs := Tube.radius_contract .fixed k
  have hp := Tube.radius_pos .fixed (k+1)
  unfold leftWall rightWall Tube.b
  constructor <;> linarith

/-- Finite-stage obligations for the fixed-scale construction. The listed
passes live on the axis of stage `k+1` and separation uses its radius. -/
abbrev FixedAxis {X : Type*} [PseudoMetricSpace X] (K : Set X) (height : X → ℝ) (k : ℕ) :=
  AxisStage K height (leftWall k) (rightWall k) (Tube.a (k+1)) (Tube.b (k+1))
    (20 * Tube.radius .fixed (k+1)) (bigRadius k) 500001

/-- Integrated geometric obstruction from stage projections and their actual
lists of buffered passes, uniform for all chord traces and continuous shortcuts. -/
theorem fixed_axis_lower_bound {X : Type*} [PseudoMetricSpace X] {K : Set X} {p q : X}
    (hK : IsClosed K) (hpK : p ∈ K) (hqK : q ∈ K) {height : X → ℝ}
    (hh : ContinuousOn height K) (hp : height p = 0) (hq : height q = 1)
    (D : ∀ k, FixedAxis K height k) :
    (∀ a : ChordTrace K p q, ENNReal.ofReal (5 / 1000000000) ≤ chordSum a.times.carrier a.value) ∧
      ENNReal.ofReal (5 / 1000000000) ≤ shortcutDist K p q := by
  have cuts (k : ℕ) := (D k).cuts
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Tube.radius_pos .fixed (k+1))))
  exact ⟨fixed_chord_lower_bound hh hp hq cuts,fixed_shortcut_lower_bound hK hpK hqK hh hp hq cuts⟩

/-- Kőnig extraction needs just a parent for each next-level interval. -/
theorem nested_branch {A : ℕ → Type*} [∀ k, Finite (A k)] [∀ k, Nonempty (A k)]
    (box : ∀ k, A k → Segment)
    (parents : ∀ k j, ∃ i, Inside (box (k+1) j) (box k i)) :
    ∃ s : ∀ k, A k, ∀ k, Inside (box (k+1) (s (k+1))) (box k (s k)) := by
  choose par hpar using parents
  let proj {i j : ℕ} (h : i ≤ j) : A j → A i :=
    Nat.leRecOn (C := fun n => A n → A i) h (fun {n} f => f ∘ par n) id
  have comp {i j k} (h : i ≤ j) (hj : j ≤ k) (x : A k) :
      proj h (proj hj x) = proj (h.trans hj) x := by
    induction k, hj using Nat.le_induction with
    | base => simp [proj, Nat.leRecOn_self]
    | succ k hj ih =>
      simpa only [proj, Nat.leRecOn_succ hj, Nat.leRecOn_succ (h.trans hj), Function.comp_apply]
        using ih (par k x)
  obtain ⟨s,hs⟩ := exists_seq_forall_proj_of_forall_finite (@proj)
    (fun _ _ => by simp [proj, Nat.leRecOn_self]) (@comp) (fun _ _ => Set.toFinite _)
  refine ⟨s,fun k => ?_⟩
  have he := hs (Nat.le_succ k)
  simp only [proj, Nat.leRecOn_succ', Function.id_comp] at he
  exact he ▸ hpar k (s (k+1))

/-- Monotone endpoints stay on the closed trace. Every gap inside their limit
has zero chord when the clean radii decrease to zero. -/
theorem clean_limit {X : Type*} [MetricSpace X] (C : TimeTrace) (σ : ℝ → X)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (J : ℕ → Segment)
    (ends : ∀ k, (J k).1 ∈ C.carrier ∧ (J k).2 ∈ C.carrier ∧ (J k).1 ≤ (J k).2)
    (nest : ∀ k, Inside (J (k+1)) (J k)) (clean : ∀ k, Clean C.carrier σ (r k) (J k)) :
    ∃ u ∈ C.carrier, ∃ v ∈ C.carrier, u ≤ v ∧
      Tendsto (fun k => (J k).1) atTop (𝓝 u) ∧ Tendsto (fun k => (J k).2) atTop (𝓝 v) ∧
      ∀ g : Gap C.carrier, Inside g.val (u,v) → σ g.val.1 = σ g.val.2 := by
  let L (k : ℕ) := (J k).1
  let R (k : ℕ) := (J k).2
  have hm : Monotone L := monotone_nat_of_le_succ fun k => (nest k).1
  have hn : Antitone R := antitone_nat_of_succ_le fun k => (nest k).2
  have hL : BddAbove (range L) := ⟨1,by rintro _ ⟨k,rfl⟩; exact (C.subset_time (ends k).1).2⟩
  have hR : BddBelow (range R) := ⟨0,by rintro _ ⟨k,rfl⟩; exact (C.subset_time (ends k).2.1).1⟩
  have hu := tendsto_atTop_ciSup hm hL
  have hv := tendsto_atTop_ciInf hn hR
  refine ⟨_,C.closed.mem_of_tendsto hu (.of_forall fun k => (ends k).1),
    _,C.closed.mem_of_tendsto hv (.of_forall fun k => (ends k).2.1),
    le_of_tendsto_of_tendsto' hu hv (fun k => (ends k).2.2),hu,hv,?_⟩
  intro g hg
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hr
  intro k
  exact (clean k g ⟨(le_ciSup hL k).trans hg.1,hg.2.trans (ciInf_le hR k)⟩).le

/-- Equal chord endpoints suffice locally on the limiting interval: the common
extension is continuous there, stays in the set and keeps both endpoint values. -/
theorem patch_limit {n : ℕ} {K : Set (Space n)} (C : TimeTrace) (σ : ℝ → Space n)
    (hs : ContinuousOn σ C.carrier) (hk : MapsTo σ C.carrier K)
    {u v : ℝ} (hu : u ∈ C.carrier) (hv : v ∈ C.carrier)
    (fill : ∀ g : Gap C.carrier, Inside g.val (u,v) → σ g.val.1 = σ g.val.2) :
    ContinuousOn (C.extend σ) (Icc u v) ∧ MapsTo (C.extend σ) (Icc u v) K ∧
      C.extend σ u = σ u ∧ C.extend σ v = σ v := by
  have sub : Icc u v ⊆ time := Icc_subset_Icc (C.subset_time hu).1 (C.subset_time hv).2
  refine ⟨(C.continuousOn_extend hs).mono sub,?_,C.extend_eq σ hu,C.extend_eq σ hv⟩
  intro t ht
  by_cases h : t ∈ C.carrier
  · rw [C.extend_eq σ h]
    exact hk h
  let g := C.gapAt (sub ht) h
  have hin : Inside g.val (u,v) := ⟨(C.left_spec (sub ht)).2 ⟨hu,ht.1⟩,
    (C.right_spec (sub ht)).2 ⟨hv,ht.2⟩⟩
  have he := fill g hin
  rw [C.extend_on_gap σ g (C.in_open_gap (sub ht) h),he,TimeTrace.blend,← add_smul]
  simpa using hk (C.gap_ends g).2

/-- Limits preserve the unoriented closed slab condition. -/
theorem across_of_tendsto {f : ℝ → ℝ} {a b : ℕ → ℝ} {u v l h : ℝ}
    {C : Set ℝ} (hf : ContinuousOn f C) (hu : u ∈ C) (hv : v ∈ C)
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (ac : ∀ k, a k ∈ C) (bc : ∀ k, b k ∈ C)
    (cross : ∀ k, Across l h (f (a k)) (f (b k))) : Across l h (f u) (f v) := by
  have A := (hf u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall ac⟩)
  have B := (hf v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,.of_forall bc⟩)
  let W : Set (ℝ × ℝ) := (Iic l ×ˢ Ici h) ∪ (Ici h ×ˢ Iic l)
  have closed : IsClosed W := (isClosed_Iic.prod isClosed_Ici).union (isClosed_Ici.prod isClosed_Iic)
  have mem (k) : (f (a k), f (b k)) ∈ W :=
    (cross k).imp id (fun e => ⟨e.2,e.1⟩)
  have out := closed.mem_of_tendsto (A.prodMk_nhds B) (.of_forall mem)
  exact out.imp id (fun e => ⟨e.2,e.1⟩)

/-- A finite nonempty tower of clean crossings at each depth yields a continuous
crossing *inside* the marked set on a nondegenerate limit interval. -/
theorem crossing_from_clean_tower {n : ℕ} {K : Set (Space n)} (C : TimeTrace)
    (σ : ℝ → Space n) (hs : ContinuousOn σ C.carrier) (hk : MapsTo σ C.carrier K)
    (height : Space n → ℝ) (hh : ContinuousOn height K) {l h : ℝ} (lh : l < h)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    {A : ℕ → Type*} [∀ k, Finite (A k)] [∀ k, Nonempty (A k)] (box : ∀ k, A k → Segment)
    (parents : ∀ k j, ∃ i, Inside (box (k+1) j) (box k i))
    (ends : ∀ k i, (box k i).1 ∈ C.carrier ∧ (box k i).2 ∈ C.carrier ∧ (box k i).1 ≤ (box k i).2)
    (clean : ∀ k i, Clean C.carrier σ (r k) (box k i))
    (slab : ∀ k i, Across l h (height (σ (box k i).1)) (height (σ (box k i).2))) :
    ∃ u ∈ C.carrier, ∃ v ∈ C.carrier, u < v ∧ ContinuousOn (C.extend σ) (Icc u v) ∧
      MapsTo (C.extend σ) (Icc u v) K ∧ Across l h (height (C.extend σ u)) (height (C.extend σ v)) := by
  obtain ⟨s,nest⟩ := nested_branch box parents
  obtain ⟨u,hu,v,hv,huv,ta,tb,fill⟩ := clean_limit C σ r hr (fun k => box k (s k))
    (fun k => ends k _) nest (fun k => clean k _)
  have cross := across_of_tendsto (hh.comp hs hk) hu hv ta tb (fun k => (ends k _).1)
    (fun k => (ends k _).2.1) (fun k => slab k _)
  obtain ⟨cont,maps,start,finish⟩ := patch_limit C σ hs hk hu hv fill
  refine ⟨u,hu,v,hv,huv.lt_of_ne ?_,cont,maps,?_⟩
  · rintro rfl
    exact lh.not_ge (cross.elim (fun e => e.2.trans e.1) (fun e => e.2.trans e.1))
  · rw [start,finish]
    exact cross

/-- A genuine continuous crossing realizes every inner tripling on the stage
axes as disjoint time crossings, which contradicts uniform continuity. -/
theorem inner_tripling_impossible {X : Type*} [MetricSpace X] {K : Set X} {height : X → ℝ}
    (hh : ContinuousOn height K) (l h : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (width : ∀ k, η ≤ h k - l k)
    (stages : ∀ k, InnerCuts K height (l k) (h k) (l (k+1)) (h (k+1)))
    {u v : ℝ} (huv : u < v) (ht : Icc u v ⊆ time) (σ : ℝ → X)
    (hs : ContinuousOn σ (Icc u v)) (hk : MapsTo σ (Icc u v) K)
    (cross : Across (l 0) (h 0) (height (σ u)) (height (σ v))) : False := by
  classical
  have fam (k : ℕ) : ∃ F : Family (Icc u v) σ height (l k) (h k) ⊤, Fintype.card F.Index = 3^k := by
    induction k with
    | zero =>
      let F : Family (Icc u v) σ height (l 0) (h 0) ⊤ := {
        Index := Unit
        box := fun _ => (u,v)
        lt_ends := fun _ => huv
        left_mem := fun _ => left_mem_Icc.mpr huv.le
        right_mem := fun _ => right_mem_Icc.mpr huv.le
        crosses := fun _ => cross
        sep := fun ne => False.elim (ne (Subsingleton.elim _ _))
        clean := fun _ _ _ => edist_lt_top .. }
      exact ⟨F,by simp [F]⟩
    | succ k ih =>
      obtain ⟨F,hF⟩ := ih
      have sub (i) : Icc (F.box i).1 (F.box i).2 ⊆ Icc u v :=
        Icc_subset_Icc (F.left_mem i).1 (F.right_mem i).2
      choose J spec ord using fun i => children_of_inner (stages k)
        (by linarith [width (k+1)]) (F.box i) ((sub i).trans ht) (F.lt_ends i).le
        (hs.mono (sub i)) (hk.mono_left (sub i)) (F.crosses i)
      let G : Family (Icc u v) σ height (l (k+1)) (h (k+1)) ⊤ := {
        Index := F.Index × Fin 3
        box := fun a => J a.1 a.2
        left_mem := fun ⟨i,j⟩ => sub i ⟨(spec i j).1.1,(spec i j).2.1.le.trans (spec i j).1.2⟩
        right_mem := fun ⟨i,j⟩ => sub i ⟨(spec i j).1.1.trans (spec i j).2.1.le,(spec i j).1.2⟩
        lt_ends := fun ⟨i,j⟩ => (spec i j).2.1
        crosses := fun ⟨i,j⟩ => (spec i j).2.2
        clean := fun _ _ _ => edist_lt_top ..
        sep := by
          rintro ⟨i,a⟩ ⟨j,b⟩ ne
          by_cases eq : i = j
          · subst j
            rcases lt_or_gt_of_ne (show a ≠ b by rintro rfl; exact ne rfl) with H|H
            · exact Or.inl (ord i a b H)
            · exact Or.inr (ord i b a H)
          · rcases F.sep eq with H|H
            · exact Or.inl ((spec i a).1.2.trans (H.trans (spec j b).1.1))
            · exact Or.inr ((spec j b).1.2.trans (H.trans (spec i a).1.1)) }
      exact ⟨G,by change Fintype.card (F.Index × Fin 3) = _; rw [Fintype.card_prod,Fintype.card_fin,hF,pow_succ]⟩
  obtain ⟨δ,hδ,pack⟩ := packing_bound ht (isCompact_Icc.uniformContinuousOn_of_continuous
    (hh.comp hs hk)) hη
  obtain ⟨k,hkpow⟩ := exists_nat_gt (1 / δ)
  obtain ⟨F,hF⟩ := fam k
  have hb := pack F.box (fun i => ⟨F.left_mem i,F.right_mem i,(F.lt_ends i).le⟩)
    (fun _ _ ne => F.sep ne) (fun i => by
      change η ≤ |height (σ (F.box i).2) - height (σ (F.box i).1)|
      rcases F.crosses i with c|c
      · exact (by linarith [width k,c.1,c.2] : η ≤ _).trans (le_abs_self _)
      · exact (by linarith [width k,c.1,c.2] : η ≤ -(_ - _)).trans (neg_le_abs _))
  have kb : k ≤ Fintype.card F.Index := hF ▸ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  exact ((div_lt_iff₀ hδ).mp hkpow).not_ge
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast kb) hδ.le).trans hb)

end Shortcut.Tree
