/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Metric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Short chords from an embedded extension of the closed normal disks -/

@[expose] public section
noncomputable section
namespace Shortcut.BishopFrame
open Set Metric
open scoped RealInnerProductSpace
variable {L R : ℝ} (F : BishopFrame L R)

private lemma nearest_normal (Y : Space 3) {u : ℝ} (hu : u ∈ Icc 0 L)
    (hmin : IsMinOn (fun q => ‖F.center q-Y‖^2) (Icc 0 L) u)
    (caps : 0 ≤ ⟪Y-F.center 0,F.tangent 0⟫ ∧ ⟪Y-F.center L,F.tangent L⟫ ≤ 0) :
    ∃ v : Space 2, F.tubeMap u v = Y ∧ ‖v‖ = dist Y (F.center u) := by
  have nonneg (q : ℝ) (hq : q ∈ Icc 0 L) :
      0 ≤ (q-u)*(2*⟪F.center u-Y,F.tangent u⟫) := by
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
      ((F.center_deriv u hu).sub_const Y).norm_sq.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc ..).segment_subset hu hq))
  have hlo := nonneg 0 (left_mem_Icc.mpr (hu.1.trans hu.2))
  have hhi := nonneg L (right_mem_Icc.mpr (hu.1.trans hu.2))
  have flip : ⟪F.center u-Y,F.tangent u⟫ = -⟪Y-F.center u,F.tangent u⟫ := by rw [← inner_neg_left,neg_sub]
  rw [flip] at hlo hhi
  have he : ⟪Y-F.center u,F.tangent u⟫ = 0 := by
    apply le_antisymm
    · rcases hu.2.eq_or_lt with rfl|h
      · exact caps.2
      · by_contra! hn
        exact (not_lt_of_ge hhi) (mul_neg_of_pos_of_neg (sub_pos.mpr h) (by linarith))
    · rcases hu.1.eq_or_lt with h|h
      · simpa [← h] using caps.1
      · by_contra! hn
        exact (not_lt_of_ge hlo) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  obtain ⟨v,hv⟩ := F.spans_normal u hu (Y-F.center u) he
  exact ⟨v, by simp [tubeMap,hv], by rw [← F.isometry u hu v,hv, dist_eq_norm]⟩

private lemma map_continuous {W : ℝ} :
    ContinuousOn (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2)
      (ClosedDiskDomain (L:=L) (R:=W)) := by
  have hc : ContinuousOn F.center (Icc 0 L) := fun s hs => (F.center_deriv s hs).continuousAt.continuousWithinAt
  have hm : MapsTo Prod.fst (ClosedDiskDomain (L:=L) (R:=W)) (Icc 0 L) := fun _ h => h.1
  exact (hc.comp continuous_fst.continuousOn hm).add
    ((F.normal_cont.comp continuous_fst.continuousOn hm).clm_apply continuous_snd.continuousOn)

/-- A chord of length at most 5R
between two radius-R disks lies in that wider tube. Distances to the nearer
endpoint cost at most half the chord; both cap inequalities hold along it. -/
theorem chord_in_wide_tube (caps : F.CapPlanes)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {v w : Space 2}
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hzw : dist (F.tubeMap s v) (F.tubeMap t w) ≤ 5*R) :
    segment ℝ (F.tubeMap s v) (F.tubeMap t w) ⊆
      (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2) '' ClosedDiskDomain (L:=L) (R:=7*R/2) := by
  let z := F.tubeMap s v
  let z' := F.tubeMap t w
  rw [segment_eq_image_lineMap]
  rintro _ ⟨c,hc,rfl⟩
  let y := AffineMap.lineMap z z' c
  have hi (b T : Space 3) : ⟪y-b,T⟫ = (1-c)*⟪z-b,T⟫ + c*⟪z'-b,T⟫ := by
    simp [y,AffineMap.lineMap_apply_module,inner_sub_left,inner_add_left,real_inner_smul_left]
    ring
  have cab : 0 ≤ ⟪y-F.center 0,F.tangent 0⟫ ∧ ⟪y-F.center L,F.tangent L⟫ ≤ 0 := by
    rw [hi,hi]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) (caps s hs v hv).1)
      (mul_nonneg hc.1 (caps t ht w hw).1),
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2) (caps s hs v hv).2)
        (mul_nonpos_of_nonneg_of_nonpos hc.1 (caps t ht w hw).2)⟩
  have hnear : dist y z ≤ 5*R/2 ∨ dist y z' ≤ 5*R/2 := by
    change dist (AffineMap.lineMap z z' c) _ ≤ _ ∨ dist (AffineMap.lineMap z z' c) _ ≤ _
    rw [dist_lineMap_left,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hc.1,abs_of_nonneg (sub_nonneg.mpr hc.2)]
    change dist z z' ≤ _ at hzw
    by_cases h : c ≤ 1/2
    · exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right h (dist_nonneg (x:=z) (y:=z'))])
    · exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right (show 1-c ≤ 1/2 by linarith) (dist_nonneg (x:=z) (y:=z'))])
  have cont : ContinuousOn (fun q => ‖F.center q-y‖^2) (Icc 0 L) :=
    fun q hq => (((F.center_deriv q hq).continuousAt.sub continuousAt_const).norm.pow 2).continuousWithinAt
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ cont
  obtain ⟨v',he,hlen⟩ := F.nearest_normal y hu hmin cab
  refine ⟨(u,v'),⟨hu,?_⟩,he⟩
  rw [mem_closedBall,dist_zero_right,hlen]
  have est (q : ℝ) (hq : q ∈ Icc 0 L) (a : Space 2) (ha : ‖a‖ ≤ R)
      (hya : dist y (F.tubeMap q a) ≤ 5*R/2) : dist y (F.center u) ≤ 7*R/2 := by
    have hm : dist y (F.center u) ≤ dist y (F.center q) := by
      rw [dist_eq_norm', dist_eq_norm']
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hmin hq)
    have ht := dist_triangle y (F.tubeMap q a) (F.center q)
    rw [dist_eq_norm (F.tubeMap q a), tubeMap,add_sub_cancel_left, F.isometry q hq] at ht
    change dist y (F.center q + F.normal q a) ≤ _ at hya
    linarith
  exact hnear.elim (est s hs v hv) (est t ht w hw)

/-- A short chord meets every intervening enlarged normal disk. Consequently
the center at every intervening parameter is within 17R/2 of the first endpoint.
This reduces no-shortcut to a single enlarged-radius embedding obligation. -/
theorem shortChord_of_wide_injective (hR : 0 ≤ R) (caps : F.CapPlanes)
    (inj : InjOn (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2)
      (ClosedDiskDomain (L:=L) (R:=7*R/2)))
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {v w : Space 2}
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hzw : dist (F.tubeMap s v) (F.tubeMap t w) ≤ 5*R)
    {u : ℝ} (hu : u ∈ uIcc s t) : dist (F.center u) (F.tubeMap s v) ≤ 17*R/2 := by
  let z := F.tubeMap s v
  let w' := F.tubeMap t w
  let W := 7*R/2
  let D := Metric.closedBall (0 : Space 2) W
  let tube := fun p : ℝ × Space 2 => F.tubeMap p.1 p.2
  have hul : u ∈ Icc 0 L := (uIcc_subset_Icc hs ht) hu
  let A := tube '' (Icc 0 u ×ˢ D)
  let B := tube '' (Icc u L ×ˢ D)
  have closedPart {i : Set ℝ} (hci : IsCompact i) (hi : i ⊆ Icc 0 L) :
      IsClosed (tube '' (i ×ˢ D)) := ((hci.prod (isCompact_closedBall ..)).image_of_continuousOn
        ((F.map_continuous (W:=W)).mono (prod_mono_left hi))).isClosed
  have hA : IsClosed A := closedPart isCompact_Icc (Icc_subset_Icc_right hul.2)
  have hB : IsClosed B := closedPart isCompact_Icc (Icc_subset_Icc_left hul.1)
  have hzv : v ∈ D := by simpa [D,W] using (show ‖v‖ ≤ 7*R/2 by linarith)
  have hww : w ∈ D := by simpa [D,W] using (show ‖w‖ ≤ 7*R/2 by linarith)
  let S := segment ℝ z w'
  have cover : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩ := F.chord_in_wide_tube caps hs ht hv hw hzw hx
    rcases le_total a u with h|h
    · exact Or.inl ⟨(a,b),⟨⟨ha.1,h⟩,hb⟩,he⟩
    · exact Or.inr ⟨(a,b),⟨⟨h,ha.2⟩,hb⟩,he⟩
  have ends : (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := by
    rcases mem_uIcc.mp hu with h|h
    · exact ⟨⟨z,left_mem_segment ..,⟨(s,v),⟨⟨hs.1,h.1⟩,hzv⟩,rfl⟩⟩,
        ⟨w',right_mem_segment ..,⟨(t,w),⟨⟨h.2,ht.2⟩,hww⟩,rfl⟩⟩⟩
    · exact ⟨⟨w',right_mem_segment ..,⟨(t,w),⟨⟨ht.1,h.1⟩,hww⟩,rfl⟩⟩,
        ⟨z,left_mem_segment ..,⟨(s,v),⟨⟨h.2,hs.2⟩,hzv⟩,rfl⟩⟩⟩
  obtain ⟨q,hq,⟨⟨a,b⟩,⟨ha,hb⟩,he⟩,⟨⟨c,e⟩,⟨hc,hh⟩,hf⟩⟩ :=
    isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) z w').isPreconnected A B hA hB cover ends.1 ends.2
  have heq := inj (x₁ := (a,b)) (x₂ := (c,e)) ⟨⟨ha.1,ha.2.trans hul.2⟩,hb⟩
    ⟨⟨hul.1.trans hc.1,hc.2⟩,hh⟩ (he.trans hf.symm)
  have hab : a=c := congrArg Prod.fst heq
  have hau : a=u := le_antisymm ha.2 (hab ▸ hc.1)
  rw [hau] at he
  have hqdist : dist (F.center u) q ≤ W := by
    rw [← he]
    change dist (F.center u) (F.center u + F.normal u b) ≤ _
    simpa [dist_eq_norm,F.isometry u hul] using (Metric.mem_closedBall.mp hb)
  obtain ⟨j,hj,hq'⟩ := (segment_eq_image_lineMap ℝ z w') ▸ hq
  have hqz : dist q z ≤ 5*R := by
    rw [←hq',dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg hj.1]
    exact (mul_le_of_le_one_left dist_nonneg hj.2).trans hzw
  exact (dist_triangle (F.center u) q z).trans (by dsimp [W] at hqdist; linarith)

end Shortcut.BishopFrame
