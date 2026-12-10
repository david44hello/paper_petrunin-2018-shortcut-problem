/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Bishop
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Joining arc-length pieces with a common position and parallel frame -/

@[expose] public section
noncomputable section
namespace Shortcut.BishopFrame
open Set Filter
open scoped Topology RealInnerProductSpace

/-- Change from the first arclength parameter to the second at station L. -/
def joinAt {E : Type*} (L : ℝ) (f g : ℝ → E) (s : ℝ) := if s < L then f s else g (s-L)

theorem joinAt_left {E : Type*} {L x : ℝ} {f g : ℝ → E} (h : f L = g 0) (hx : x ≤ L) :
    joinAt L f g x = f x := by
  rcases hx.eq_or_lt with rfl|hlt <;> simp [joinAt, *]

theorem cont_join {E : Type*} [TopologicalSpace E] {L M : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 M)) (h : f L = g 0) :
    ContinuousOn (joinAt L f g) (Icc 0 (L+M)) := by
  have left := hf.congr (fun x hx => joinAt_left h hx.2)
  have shift : MapsTo (fun x : ℝ => x-L) (Icc L (L+M)) (Icc 0 M) := by
    intro x hx; constructor <;> linarith [hx.1,hx.2]
  have right := (hg.comp (continuous_id.sub continuous_const).continuousOn shift).congr
    (g := joinAt L f g) fun x hx => by simp [joinAt,not_lt.mpr hx.1]
  exact (left.union_of_isClosed right isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc

theorem deriv_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {f g df dg : ℝ → E}
    (hf : ∀ x ∈ Icc 0 L, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc 0 M, HasDerivAt g (dg x) x)
    (val : f L = g 0) (dir : df L = dg 0) (s : ℝ) (hs : s ∈ Icc 0 (L+M)) :
    HasDerivAt (joinAt L f g) (joinAt L df dg s) s := by
  have right {x : ℝ} (hx : x-L ∈ Icc 0 M) : HasDerivAt (fun y => g (y-L)) (dg (x-L)) x := by
    simpa [Function.comp_def] using (hg _ hx).scomp x ((hasDerivAt_id x).sub_const L)
  rcases lt_trichotomy s L with hl|rfl|hr
  · rw [joinAt_left dir hl.le]
    apply (hf s ⟨hs.1,hl.le⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy using ite_eq_left hy
  · rw [joinAt_left dir le_rfl,← hasDerivWithinAt_univ,← Iic_union_Ici (a := s)]
    apply HasDerivWithinAt.union
    · exact (hf s ⟨hL,le_rfl⟩).hasDerivWithinAt.congr (fun x hx => joinAt_left val hx) (joinAt_left val le_rfl)
    · have ds : df s = dg (s-s) := by simpa using dir
      rw [ds]
      apply (right (x := s) (by simpa using (left_mem_Icc.mpr hM))).hasDerivWithinAt.congr
      · intro x hx; exact ite_eq_right (not_lt.mpr hx)
      · exact ite_eq_right (lt_irrefl s)
  · have hshift : s-L ∈ Icc 0 M := ⟨by linarith,by linarith [hs.2]⟩
    rw [show joinAt L df dg s = dg (s-L) from ite_eq_right (not_lt.mpr hr.le)]
    apply (right hshift).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy using ite_eq_right (not_lt.mpr hy.le)

theorem deriv_join_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L M : ℝ} {f g df dg : ℝ → E}
    (hf : ∀ x ∈ Ico 0 L, HasDerivWithinAt f (df x) (Ici x) x)
    (hg : ∀ x ∈ Ico 0 M, HasDerivWithinAt g (dg x) (Ici x) x)
    (s : ℝ) (hs : s ∈ Ico 0 (L+M)) :
    HasDerivWithinAt (joinAt L f g) (joinAt L df dg s) (Ici s) s := by
  rcases lt_or_ge s L with hl|hr
  · rw [show joinAt L df dg s = df s from ite_eq_left hl]
    apply (hf _ ⟨hs.1,hl⟩).congr_of_eventuallyEq_of_mem _ (le_refl s)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with y hy using ite_eq_left hy
  · have ht : s-L ∈ Ico 0 M := ⟨sub_nonneg.mpr hr,by linarith [hs.2]⟩
    have hm : MapsTo (fun x : ℝ => x-L) (Ici s) (Ici (s-L)) :=
      fun _ hx => sub_le_sub_right hx _
    have h : HasDerivWithinAt (fun x => g (x-L)) (dg (s-L)) (Ici s) s := by
      simpa [Function.comp_def] using (hg _ ht).scomp s ((hasDerivAt_id s).sub_const L).hasDerivWithinAt hm
    rw [show joinAt L df dg s = dg (s-L) from ite_eq_right hr.not_gt]
    apply h.congr (fun x hx => ite_eq_right (not_lt.mpr (hr.trans hx))) (ite_eq_right hr.not_gt)

variable {L M R : ℝ}

/-- The curvature may jump at the join. Its value there is the right-hand
curvature, while the tangent and both normal columns match on the two sides. -/
def join (F : BishopFrame L R) (G : BishopFrame M R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hC : F.center L = G.center 0) (hT : F.tangent L = G.tangent 0)
    (hN : F.normal L = G.normal 0) : BishopFrame (L+M) R where
  center := joinAt L F.center G.center
  tangent := joinAt L F.tangent G.tangent
  normal := joinAt L F.normal G.normal
  curvature := joinAt L F.curvature G.curvature
  center_deriv := deriv_join hL hM F.center_deriv G.center_deriv hC hT
  tangent_cont := cont_join F.tangent_cont G.tangent_cont hT
  normal_cont := cont_join F.normal_cont G.normal_cont hN
  unit := by
    intro s hs
    by_cases h : s < L
    · simpa [joinAt,h] using F.unit s ⟨hs.1,h.le⟩
    · simpa [joinAt,h] using G.unit (s-L) ⟨by linarith,by linarith [hs.2]⟩
  isometry := by
    intro s hs v
    by_cases h : s < L
    · simpa [joinAt,h] using F.isometry s ⟨hs.1,h.le⟩ v
    · simpa [joinAt,h] using G.isometry (s-L) ⟨by linarith,by linarith [hs.2]⟩ v
  orthogonal := by
    intro s hs v
    by_cases h : s < L
    · simpa [joinAt,h] using F.orthogonal s ⟨hs.1,h.le⟩ v
    · simpa [joinAt,h] using G.orthogonal (s-L) ⟨by linarith,by linarith [hs.2]⟩ v
  spans_normal := by
    intro s hs x hx
    by_cases h : s < L
    · simp only [joinAt,ite_eq_left h] at *
      exact F.spans_normal _ ⟨hs.1,h.le⟩ x hx
    · simp only [joinAt,ite_eq_right h] at *
      exact G.spans_normal _ ⟨by linarith,by linarith [hs.2]⟩ x hx
  tangent_right := by
    intro s hs
    have h := deriv_join_right F.tangent_right G.tangent_right s hs
    by_cases e : s < L <;> simpa [joinAt,e] using h
  normal_right := by
    intro s hs
    have h := deriv_join_right F.normal_right G.normal_right s hs
    by_cases e : s < L <;> simpa [joinAt,e] using h
  curvature_bound := by
    intro s hs
    by_cases h : s < L
    · simpa [joinAt,h] using F.curvature_bound s ⟨hs.1,h⟩
    · simpa [joinAt,h] using G.curvature_bound (s-L) ⟨by linarith,by linarith [hs.2]⟩

end Shortcut.BishopFrame
