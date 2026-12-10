/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Fin.Basic

/-! # Lifting ordered projection cuts through a closed trace -/

@[expose] public section
noncomputable section
namespace Shortcut.Tree
open Set
open scoped ENNReal

abbrev Segment := ℝ × ℝ

def Inside (J I : Segment) : Prop := I.1 ≤ J.1 ∧ J.2 ≤ I.2
def Apart (I J : Segment) : Prop := I.2 ≤ J.1 ∨ J.2 ≤ I.1
def Across (l h x y : ℝ) : Prop := (x ≤ l ∧ h ≤ y) ∨ (y ≤ l ∧ h ≤ x)

variable {X : Type*} [PseudoEMetricSpace X]

def Clean (C : Set ℝ) (σ : ℝ → X) (r : ℝ≥0∞) (I : Segment) : Prop :=
  ∀ g : Gap C, Inside g.val I → edist (σ g.val.1) (σ g.val.2) < r

/-- A projected level reached from below at a trace point, possibly by a short chord. -/
def Captured (K : Set X) (θ : X → ℝ) (r : ℝ≥0∞) (t : ℝ) (y : X) : Prop :=
  y ∈ K ∧ ∃ x ∈ K, edist x y < r ∧ θ x ≤ t ∧ t ≤ θ y

/-- Geometric input on the stage axis alone. For each crossing choose an oriented
projection and ordered pairs of cuts. The short-chord separation test puts the
right endpoints of chords straddling these cuts on opposite sides of the next slab. -/
def StageCuts (K : Set X) (height : X → ℝ) (l h l' h' : ℝ) (r : ℝ≥0∞) (B : ℕ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, Across l h (height x) (height y) →
    ∃ θ : X → ℝ, ContinuousOn θ K ∧ ∃ a b : Fin B → ℝ,
      (∀ i, θ x ≤ a i ∧ a i ≤ b i ∧ b i ≤ θ y) ∧
      (∀ i j, i < j → b i ≤ a j) ∧
      ∀ i u v, Captured K θ r (a i) u → Captured K θ r (b i) v →
        Across l' h' (height u) (height v)

/-- Convert the geometric no-shortcut estimate on centerline abscissas and
the ordered pass itinerary into the cut interface. Orient the tube parameter
from the first marked point to the second (negate both parameterizations
for a reversed traverse). No curve or time-trace data occur in these inputs. -/
theorem stageCuts_of_axis {K : Set X} {height : X → ℝ} {l h L H tol : ℝ}
    {r : ℝ≥0∞} {B : ℕ}
    (geom : ∀ x ∈ K, ∀ y ∈ K, Across l h (height x) (height y) →
      ∃ θ : X → ℝ, ContinuousOn θ K ∧ ∃ axis : ℝ → ℝ,
        (∀ z ∈ K, ∀ w ∈ K, edist z w < r → ∀ t ∈ Icc (θ z) (θ w),
          |axis t - height w| ≤ tol) ∧
        ∃ a b : Fin B → ℝ, (∀ i, θ x ≤ a i ∧ a i ≤ b i ∧ b i ≤ θ y) ∧
          (∀ i j, i < j → b i ≤ a j) ∧ ∀ i, Across L H (axis (a i)) (axis (b i))) :
    StageCuts K height l h (L + tol) (H - tol) r B := by
  intro x hx y hy hxy
  obtain ⟨θ,hθ,axis,sep,a,b,bounds,ord,pass⟩ := geom x hx y hy hxy
  refine ⟨θ,hθ,a,b,bounds,ord,?_⟩
  intro i u v cu cv
  obtain ⟨hu,z,hz,ds,za,au⟩ := cu
  obtain ⟨hv,w,hw,ds',wb,bv⟩ := cv
  have ha := abs_le.mp (sep z hz u hu ds _ ⟨za,au⟩)
  have hb := abs_le.mp (sep w hw v hv ds' _ ⟨wb,bv⟩)
  rcases pass i with H|H
  · left; constructor <;> linarith [H.1,H.2,ha.1,ha.2,hb.1,hb.2]
  · right; constructor <;> linarith [H.1,H.2,ha.1,ha.2,hb.1,hb.2]

/-- Geometric data of one actual tube. The itinerary only concerns subintervals
of its parameter axis. The no-shortcut estimate concerns pairs of points of K. -/
structure AxisStage (K : Set X) (height : X → ℝ) (l h L H tol : ℝ) (r : ℝ≥0∞) (B : ℕ) where
  length : ℝ
  project : X → ℝ
  axis : ℝ → ℝ
  continuous : ContinuousOn project K
  range_project : MapsTo project K (Icc 0 length)
  separation : ∀ z ∈ K, ∀ w ∈ K, edist z w < r → ∀ t ∈ uIcc (project z) (project w),
    |axis t - height w| ≤ tol
  itinerary : ∀ s ∈ Icc 0 length, ∀ t ∈ Icc 0 length, s ≤ t →
    Across (l + tol) (h - tol) (axis s) (axis t) →
    ∃ P : List Segment, P.length = B ∧ P.Pairwise (fun a b => a.2 ≤ b.1) ∧
      ∀ J ∈ P, Inside J (s,t) ∧ J.1 ≤ J.2 ∧ Across L H (axis J.1) (axis J.2)

private theorem across_swap {l h x y : ℝ} (a : Across l h x y) : Across l h y x := a.symm

/-- Both orientations of the projected endpoints use the very same itinerary
and short-chord bound. A decreasing traverse reads the list in reverse order. -/
theorem AxisStage.cuts {K : Set X} {height : X → ℝ} {l h L H tol : ℝ}
    {r : ℝ≥0∞} {B : ℕ} (D : AxisStage K height l h L H tol r B) (hr : 0 < r) :
    StageCuts K height l h (L+tol) (H-tol) r B := by
  apply stageCuts_of_axis
  intro x hx y hy cross
  have close (z : X) (hz : z ∈ K) := abs_le.mp (D.separation z hz z hz (by simpa using hr)
    (D.project z) left_mem_uIcc)
  have guard : Across (l+tol) (h-tol) (D.axis (D.project x)) (D.axis (D.project y)) := by
    obtain ⟨hxl,hxr⟩ := close x hx
    obtain ⟨hyl,hyr⟩ := close y hy
    rcases cross with e|e
    · left; constructor <;> linarith [e.1,e.2]
    · right; constructor <;> linarith [e.1,e.2]
  have passes {s t : ℝ} (sok : s ∈ Icc 0 D.length) (tok : t ∈ Icc 0 D.length) (st : s ≤ t)
      (en : Across (l+tol) (h-tol) (D.axis s) (D.axis t)) :
      ∃ J : Fin B → Segment, (∀ i, Inside (J i) (s,t) ∧ (J i).1 ≤ (J i).2 ∧
        Across L H (D.axis (J i).1) (D.axis (J i).2)) ∧ ∀ i j, i < j → (J i).2 ≤ (J j).1 := by
    obtain ⟨P,hP,ordered,ok⟩ := D.itinerary s sok t tok st en
    subst B
    exact ⟨P.get, fun i => ok _ (List.get_mem ..), List.pairwise_iff_get.mp ordered⟩
  rcases le_total (D.project x) (D.project y) with hxy|hyx
  · obtain ⟨J,spec,ord⟩ := passes (D.range_project hx) (D.range_project hy) hxy guard
    exact ⟨D.project,D.continuous,D.axis,fun z hz w hw ds t ht =>
      D.separation z hz w hw ds t (Icc_subset_uIcc ht),fun i => (J i).1,fun i => (J i).2,
      fun i => ⟨(spec i).1.1,(spec i).2.1,(spec i).1.2⟩,ord,fun i => (spec i).2.2⟩
  · obtain ⟨J,spec,ord⟩ := passes (D.range_project hy) (D.range_project hx) hyx (across_swap guard)
    refine ⟨fun z => -D.project z,D.continuous.neg,fun t => D.axis (-t),?_,
      fun i => -(J i.rev).2,fun i => -(J i.rev).1,?_,?_,?_⟩
    · intro z hz w hw ds t ht
      exact D.separation z hz w hw ds _ (mem_uIcc_of_ge (by linarith [ht.2]) (by linarith [ht.1]))
    · intro i
      exact ⟨neg_le_neg (spec i.rev).1.2,neg_le_neg (spec i.rev).2.1,neg_le_neg (spec i.rev).1.1⟩
    · intro i j e
      exact neg_le_neg (ord _ _ (Fin.rev_lt_rev.mpr e))
    · intro i
      simpa only [neg_neg] using across_swap (spec i.rev).2.2

private theorem first_cut {C : Set ℝ} (hc : IsClosed C) (ht : C ⊆ time)
    {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≤ b)
    {F : ℝ → ℝ} (hf : ContinuousOn F C) {s : ℝ} (has : F a ≤ s) (hsb : s ≤ F b) :
    ∃ v, IsLeast ((C ∩ Icc a b) ∩ F ⁻¹' Ici s) v ∧
      (F v = s ∨ ∃ g : Gap C, Inside g.val (a,b) ∧ g.val.2 = v ∧ g.val.1 ∈ C ∧ F g.val.1 ≤ s) := by
  let D := C ∩ Icc a b
  have hd : IsClosed D := hc.inter isClosed_Icc
  have hD : ContinuousOn F D := hf.mono inter_subset_left
  have hcomp : IsCompact (D ∩ F ⁻¹' Ici s) := isCompact_Icc.of_isClosed_subset
    (hD.preimage_isClosed_of_isClosed hd isClosed_Ici) (fun _ hx => hx.1.2)
  obtain ⟨v,hv⟩ := hcomp.exists_isLeast ⟨b, ⟨⟨hb,hab,le_rfl⟩,hsb⟩⟩
  refine ⟨v,hv, ?_⟩
  by_cases he : F v = s
  · exact Or.inl he
  right
  have hvD : v ∈ D := hv.1.1
  let E := C ∩ Icc a v
  have hE : IsClosed E := hc.inter isClosed_Icc
  have hcomp' : IsCompact (E ∩ F ⁻¹' Iic s) := isCompact_Icc.of_isClosed_subset
    ((hf.mono inter_subset_left).preimage_isClosed_of_isClosed hE isClosed_Iic)
    (fun _ hx => hx.1.2)
  obtain ⟨w,hw⟩ := hcomp'.exists_isGreatest ⟨a, ⟨⟨ha,le_rfl,hvD.2.1⟩,has⟩⟩
  have hwE : w ∈ E := hw.1.1
  have hwv : w < v := hwE.2.2.lt_of_ne (fun e => he ((e ▸ hw.1.2 : F v ≤ s).antisymm hv.1.2))
  have hgap : Disjoint (Ioo w v) C := by
    rw [disjoint_left]
    intro z hz hzC
    rcases le_total (F z) s with h|h
    · exact hz.1.not_ge (hw.2 ⟨⟨hzC,hwE.2.1.trans hz.1.le,hz.2.le⟩,h⟩)
    · exact hz.2.not_ge (hv.2 ⟨⟨hzC,hwE.2.1.trans hz.1.le,hz.2.le.trans hvD.2.2⟩,h⟩)
  exact ⟨⟨(w,v),ht hwE.1,ht hvD.1,hwv,Or.inl hwE.1,Or.inl hvD.1,hgap⟩,
    ⟨hwE.2.1,hvD.2.2⟩,rfl,hwE.1,hw.1.2⟩

/-- A clean crossing generates the full family of candidate time intervals.
Monotonicity of first hitting times gives disjoint interiors even at flat spots. -/
theorem children_of_cuts {K : Set X} {height : X → ℝ} {l h l' h' : ℝ} {r : ℝ≥0∞}
    {B : ℕ} (stage : StageCuts K height l h l' h' r B) (hr : 0 < r) (width : l' < h')
    {C : Set ℝ} (hc : IsClosed C) (ht : C ⊆ time) {σ : ℝ → X} (hs : ContinuousOn σ C)
    (hk : MapsTo σ C K) (I : Segment) (ha : I.1 ∈ C) (hb : I.2 ∈ C) (hab : I.1 ≤ I.2)
    (cross : Across l h (height (σ I.1)) (height (σ I.2))) (clean : Clean C σ r I) :
    ∃ J : Fin B → Segment,
      (∀ i, Inside (J i) I ∧ (J i).1 ∈ C ∧ (J i).2 ∈ C ∧ (J i).1 < (J i).2 ∧
        Across l' h' (height (σ (J i).1)) (height (σ (J i).2))) ∧
      ∀ i j, i < j → (J i).2 ≤ (J j).1 := by
  obtain ⟨θ,hθ,a,b,hsides,horder,hcapture⟩ := stage _ (hk ha) _ (hk hb) cross
  let F := θ ∘ σ
  let levels := Icc (F I.1) (F I.2)
  have pick (s : levels) : ∃ v, IsLeast ((C ∩ Icc I.1 I.2) ∩ F ⁻¹' Ici s.val) v ∧
      Captured K θ r s.val (σ v) := by
    obtain ⟨v,hv,he⟩ := first_cut hc ht ha hb hab (hθ.comp hs hk) s.2.1 s.2.2
    have hvC := hv.1.1.1
    refine ⟨v,hv,hk hvC,?_⟩
    rcases he with eq | ⟨g,hg,rfl,hc',hl⟩
    · exact ⟨_,hk hvC,by simpa using hr,eq.le,eq.ge⟩
    · exact ⟨_,hk hc',clean g hg,hl,hv.1.2⟩
  choose t htmin hcap using pick
  have order : Monotone t := fun s q hs => (htmin s).2 ⟨(htmin q).1.1,(show s.val ≤ q.val from hs).trans (htmin q).1.2⟩
  let A (i : Fin B) : levels := ⟨a i,(hsides i).1,(hsides i).2.1.trans (hsides i).2.2⟩
  let D (i : Fin B) : levels := ⟨b i,(hsides i).1.trans (hsides i).2.1,(hsides i).2.2⟩
  refine ⟨fun i => (t (A i), t (D i)), ?_, fun i j hij => order (horder i j hij)⟩
  intro i
  have c := hcapture i _ _ (hcap (A i)) (hcap (D i))
  refine ⟨⟨(htmin _).1.1.2.1, (htmin _).1.1.2.2⟩,(htmin _).1.1.1,(htmin _).1.1.1,
    (order (show A i ≤ D i from (hsides i).2.1)).lt_of_ne ?_, c⟩
  intro e
  rw [e] at c
  exact width.not_ge (c.elim (fun p => p.2.trans p.1) (fun p => p.2.trans p.1))

/-- Inner itinerary data on the stage axis: only exact projection fibers occur
in the connected-curve argument. The paper uses three subpasses per parent. -/
def InnerCuts (K : Set X) (height : X → ℝ) (l h l' h' : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, Across l h (height x) (height y) →
    ∃ θ : X → ℝ, ContinuousOn θ K ∧ ∃ a b : Fin 3 → ℝ,
      (∀ i, θ x ≤ a i ∧ a i ≤ b i ∧ b i ≤ θ y) ∧
      (∀ i j, i < j → b i ≤ a j) ∧
      ∀ i, ∀ u ∈ K, ∀ v ∈ K, θ u = a i → θ v = b i → Across l' h' (height u) (height v)

/-- Three separated crossings in space-time obtained from the three ordered axis cuts. -/
theorem children_of_inner {K : Set X} {height : X → ℝ} {l h l' h' : ℝ}
    (stage : InnerCuts K height l h l' h') (width : l' < h') (I : Segment)
    (ht : Icc I.1 I.2 ⊆ time) (hab : I.1 ≤ I.2) {σ : ℝ → X}
    (hs : ContinuousOn σ (Icc I.1 I.2)) (hk : MapsTo σ (Icc I.1 I.2) K)
    (cross : Across l h (height (σ I.1)) (height (σ I.2))) :
    ∃ J : Fin 3 → Segment, (∀ i, Inside (J i) I ∧ (J i).1 < (J i).2 ∧
      Across l' h' (height (σ (J i).1)) (height (σ (J i).2))) ∧
      ∀ i j, i < j → (J i).2 ≤ (J j).1 := by
  obtain ⟨θ,hθ,a,b,hsides,horder,hcap⟩ := stage _ (hk (left_mem_Icc.mpr hab))
    _ (hk (right_mem_Icc.mpr hab)) cross
  let F := θ ∘ σ
  let levels := Icc (F I.1) (F I.2)
  have pick (s : levels) : ∃ v,
      IsLeast (((Icc I.1 I.2) ∩ Icc I.1 I.2) ∩ F ⁻¹' Ici s.val) v ∧ F v = s.val := by
    obtain ⟨v,hv,he⟩ := first_cut isClosed_Icc ht (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab (hθ.comp hs hk) s.2.1 s.2.2
    refine ⟨v,hv,he.elim id ?_⟩
    rintro ⟨g,hg,-,-,-⟩
    obtain ⟨z,hz,hz'⟩ := exists_between g.property.2.2.1
    exact False.elim (disjoint_left.mp g.property.2.2.2.2.2 ⟨hz,hz'⟩
      ⟨hg.1.trans hz.le,hz'.le.trans hg.2⟩)
  choose t hmin he using pick
  have mono : Monotone t := fun s q hs => (hmin s).2
    ⟨(hmin q).1.1,(show s.val ≤ q.val from hs).trans (hmin q).1.2⟩
  let A (i : Fin 3) : levels := ⟨a i,(hsides i).1,(hsides i).2.1.trans (hsides i).2.2⟩
  let B (i : Fin 3) : levels := ⟨b i,(hsides i).1.trans (hsides i).2.1,(hsides i).2.2⟩
  refine ⟨fun i => (t (A i),t (B i)),?_,fun i j hij => mono (horder i j hij)⟩
  intro i
  have c := hcap i _ (hk (hmin (A i)).1.1.1) _ (hk (hmin (B i)).1.1.1) (he _) (he _)
  refine ⟨⟨(hmin _).1.1.1.1,(hmin _).1.1.1.2⟩,
    (mono (show A i ≤ B i from (hsides i).2.1)).lt_of_ne ?_,c⟩
  intro e
  rw [e] at c
  exact width.not_ge (c.elim (fun p => p.2.trans p.1) (fun p => p.2.trans p.1))

end Shortcut.Tree
