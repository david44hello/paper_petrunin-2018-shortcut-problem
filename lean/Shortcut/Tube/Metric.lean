/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Bishop
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Chord distance inside an embedded Bishop tube -/

@[expose] public section
noncomputable section
namespace Shortcut.BishopFrame
open Set
open scoped RealInnerProductSpace
variable {L R : ℝ} (F : BishopFrame L R)

private theorem increment {a b m : ℝ} (hab : a ≤ b) {f df : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (df t) (Ici t) t)
    (hb : ∀ t ∈ Ico a b, m ≤ df t) : m*(b-a) ≤ f b - f a := by
  let line := fun x : ℝ => f a + m*(x-a)
  have hline (x : ℝ) : HasDerivAt line m x := by
    simpa only [line, id_eq, mul_one] using ((((hasDerivAt_id x).sub_const a).const_mul m).const_add (f a))
  have h := image_le_of_deriv_right_le_deriv_boundary (f := line)
    (fun x _ => (hline x).continuousAt.continuousWithinAt)
    (fun x _ => (hline x).hasDerivWithinAt) (by simp [line]) hc hd hb (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  dsimp [line] at h
  linarith

private theorem tangent_close (hR : 0 < R) {a b : ℝ} (ha : a ∈ Icc 0 L)
    (hb : b ∈ Icc 0 L) (hab : a ≤ b) (hsmall : b-a ≤ 2*R) : 7/8 ≤ ⟪F.tangent a, F.tangent b⟫ := by
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (F.tangent_cont.mono (Icc_subset_Icc ha.1 hb.2))
    (fun x hx => F.tangent_right x ⟨ha.1.trans hx.1, hx.2.trans_le hb.2⟩)
    (C := 1/(4*R)) (fun x hx => by
      rw [F.isometry x ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩]
      exact F.curvature_bound x ⟨ha.1.trans hx.1, hx.2.trans_le hb.2⟩) b ⟨hab,le_rfl⟩
  have hnorm : ‖F.tangent b - F.tangent a‖ ≤ 1/2 := by
    calc
      _ ≤ _ := h
      _ ≤ 1/(4*R)*(2*R) := by gcongr
      _ = _ := by field_simp; ring
  have he := norm_sub_sq_real (F.tangent b) (F.tangent a)
  rw [F.unit a ha, F.unit b hb, real_inner_comm] at he
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (F.tangent b-F.tangent a)]) hnorm]

/-- Projection of a short offset arc onto a tangent anywhere in the parameter interval. -/
private theorem projected (hR : 0 < R) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
    (hab : a ≤ b) (hsmall : b-a ≤ 2*R) {v : Space 2} (hv : ‖v‖ ≤ 2/5*R)
    {c : ℝ} (hc : c ∈ Icc a b) :
    3/4*(b-a) ≤ ⟪F.tubeMap b v - F.tubeMap a v, F.tangent c⟫ := by
  rw [inner_sub_left]
  apply increment (df := fun t => F.alpha t v * ⟪F.tangent t,F.tangent c⟫) hab ((F.tubeMap_cont v).mono (Icc_subset_Icc ha.1 hb.2) |>.inner continuousOn_const)
  · intro t ht
    exact (F.offset_right v ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩).inner ℝ
      (hasDerivWithinAt_const t (Ici t) (F.tangent c)) |>.congr_deriv (by simp [real_inner_smul_left])
  · intro t ht
    have htc : t ∈ Icc 0 L := ⟨ha.1.trans ht.1,ht.2.le.trans hb.2⟩
    have hcc : c ∈ Icc 0 L := ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩
    have hi : 7/8 ≤ ⟪F.tangent t, F.tangent c⟫ := by
      rcases le_total t c with h | h
      · exact F.tangent_close hR htc hcc h (by linarith [ht.1,hc.2])
      · rw [real_inner_comm]
        exact F.tangent_close hR hcc htc h (by linarith [hc.1,ht.2])
    have hal := (F.alpha_bounds hR ⟨htc.1,ht.2.trans_le hb.2⟩ hv).1
    exact (by norm_num : (3:ℝ)/4 ≤ (1-(2/5)/4)*(7/8)).trans
      (mul_le_mul hal hi (by norm_num) (by linarith))

private theorem short_parameter (hR : 0 < R) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
    (hab : a ≤ b) (hsmall : b-a ≤ 2*R) {v w : Space 2} (hv : ‖v‖ ≤ 2/5*R) (hw : ‖w‖ ≤ 2/5*R) :
    9/16*(b-a)^2 + ‖w-v‖^2 ≤ ‖F.tubeMap b w - F.tubeMap a v‖^2 := by
  let P := F.tubeMap a v
  let f := fun t => ‖F.tubeMap t w - P‖^2
  let g := fun t : ℝ => 9/16*(t-a)^2 + ‖w-v‖^2
  have hf (t : ℝ) (ht : t ∈ Ico a b) := ((F.offset_right w
    ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩).sub_const P).norm_sq
  have hg (t : ℝ) : HasDerivAt g (2*(9/16)*(t-a)) t := by
    simpa [g, mul_assoc, mul_left_comm, mul_comm] using
      ((((hasDerivAt_id t).sub_const a).pow 2).const_mul (9/16:ℝ)).add_const (‖w-v‖^2)
  apply image_le_of_deriv_right_le_deriv_boundary (f := g) (B := f)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt) ?_
    (((F.tubeMap_cont w).sub continuousOn_const).norm.pow 2 |>.mono (Icc_subset_Icc ha.1 hb.2)) hf ?_ ⟨hab,le_rfl⟩
  · simp [g,f,P,tubeMap, ← map_sub, F.isometry a ha]
  · intro t ht
    have htc : t ∈ Icc 0 L := ⟨ha.1.trans ht.1, ht.2.le.trans hb.2⟩
    have hp := F.projected hR ha htc ht.1 (by linarith [ht.2]) hv (c := t) ⟨ht.1, le_rfl⟩
    have he : ⟪F.tubeMap t w - P, F.tangent t⟫ = ⟪F.tubeMap t v - P, F.tangent t⟫ := by
      have ho (u : Space 2) : ⟪F.normal t u,F.tangent t⟫ = 0 :=
        (real_inner_comm ..).trans (F.orthogonal t htc u)
      simp [tubeMap, inner_sub_left, inner_add_left, ho]
    rw [real_inner_smul_right, he]
    have hal := (F.alpha_bounds hR ⟨htc.1,ht.2.trans_le hb.2⟩ hw).1
    have hmul := mul_le_mul (by linarith : 3/4 ≤ F.alpha t w) hp (by linarith [ht.1]) (by linarith)
    dsimp [P] at *
    linarith


/-- Inward-facing end caps: the tube is between the two supporting end planes.
For the horizontal end cylinders these inequalities are exactly the two faces
of the unit slab. -/
def CapPlanes : Prop := ∀ t ∈ Icc 0 L, ∀ w : Space 2, ‖w‖ ≤ R →
  0 ≤ ⟪F.tubeMap t w - F.center 0, F.tangent 0⟫ ∧
  ⟪F.tubeMap t w - F.center L, F.tangent L⟫ ≤ 0

/-- The printed slab and its horizontal end tangents supply both supporting
planes used in the tube metric estimate. -/
theorem capPlanes_of_slab
    (hbox : ∀ s ∈ Icc 0 L, ∀ v : Space 2, ‖v‖ ≤ R → F.tubeMap s v 0 ∈ Icc 0 1)
    (h0 : F.center 0 0 = 0) (hL : F.center L 0 = 1)
    (ht0 : F.tangent 0 = !₂[1,0,0]) (htL : F.tangent L = !₂[1,0,0]) : F.CapPlanes := by
  have coord (x : Space 3) : ⟪x,(!₂[1,0,0] : Space 3)⟫ = x 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ]
  intro s hs v hv
  obtain ⟨hl,hu⟩ := hbox s hs v hv
  rw [ht0,htL,coord,coord]
  change 0 ≤ F.tubeMap s v 0 - F.center 0 0 ∧ F.tubeMap s v 0 - F.center L 0 ≤ 0
  rw [h0,hL]
  exact ⟨by linarith,by linarith⟩

def ClosedDiskDomain := Icc 0 L ×ˢ Metric.closedBall (0 : Space 2) R

private theorem perpendicular_at_min {a b u : ℝ} {Y : Space 3}
    (hu : u ∈ Icc a b) (hu' : u ∈ Icc 0 L)
    (hmin : IsMinOn (fun q => ‖F.center q-Y‖^2) (Icc a b) u)
    (left : u ≠ 0 → a < u) (right : u ≠ L → u < b)
    (caps : 0 ≤ ⟪Y-F.center 0,F.tangent 0⟫ ∧ ⟪Y-F.center L,F.tangent L⟫ ≤ 0) :
    ⟪Y-F.center u,F.tangent u⟫ = 0 := by
  have hab := hu.1.trans hu.2
  have hdir (q : ℝ) (hq : q ∈ Icc a b) : 0 ≤ (q-u)*(2*⟪F.center u-Y,F.tangent u⟫) := by
    have hder := ((F.center_deriv u hu').sub_const Y).norm_sq
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hder.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hu hq))
  have horth : ⟪Y-F.center u,F.tangent u⟫ = 0 := by
    have hlo := hdir a ⟨le_rfl,hab⟩
    have hhi := hdir b ⟨hab,le_rfl⟩
    have flip : ⟪F.center u-Y,F.tangent u⟫ = -⟪Y-F.center u,F.tangent u⟫ := by
      rw [← inner_neg_left, neg_sub]
    rw [flip] at hlo hhi
    apply le_antisymm
    · by_cases h : u = L
      · simpa [h] using caps.2
      · have hh : u < b := right h
        by_contra! hn
        exact (not_lt_of_ge hhi) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · by_cases h : u = 0
      · simpa [h] using caps.1
      · have hh : a < u := left h
        by_contra! hn
        exact (not_lt_of_ge hlo) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  exact horth

/-- A point of the inner tube within half a radius of another has its parameter
within two radii. Minimize distance to the centerline on a truncated interval;
the artificial ends are excluded by projecting onto the starting tangent. -/
private theorem localize (hR : 0 < R) (hcap : F.CapPlanes)
    (hinj : InjOn (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2) (ClosedDiskDomain (L:=L) (R:=R)))
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {v w : Space 2}
    (hv : ‖v‖ ≤ 2/5*R) (hw : ‖w‖ ≤ 2/5*R)
    (hnear : ‖F.tubeMap t w - F.tubeMap s v‖ < R/2) : |t-s| < 2*R := by
  let X := F.tubeMap s v
  let Y := F.tubeMap t w
  let a := max 0 (s-2*R)
  let b := min L (s+2*R)
  have hs' : s ∈ Icc a b := ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have hab := hs'.1.trans hs'.2
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc (le_max_left ..) (min_le_left ..)
  let f := fun u => ‖F.center u - Y‖^2
  have hc : ContinuousOn f (Icc a b) := fun u hu => by
    exact (((F.center_deriv u (hsub hu)).continuousAt.sub continuousAt_const).norm.pow 2).continuousWithinAt
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, hs'⟩ hc
  have hu' := hsub hu
  have hsq : ‖F.center u-Y‖^2 ≤ ‖F.center s-Y‖^2 := hmin hs'
  have hnorm : ‖F.center u-Y‖ ≤ ‖F.center s-Y‖ := by nlinarith [norm_nonneg (F.center s-Y)]
  have hx : ‖F.center s-X‖ = ‖v‖ := by simp [X,tubeMap,F.isometry s hs]
  have hy : ‖F.center u-Y‖ < 9/10*R := calc
    _ ≤ _ := hnorm
    _ ≤ ‖F.center s-X‖ + ‖X-Y‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ < _ := by rw [hx,norm_sub_rev X Y]; dsimp [X,Y]; linarith
  have hdist : |u-s| ≤ 2*R := abs_le.mpr ⟨by linarith [(le_max_right 0 (s-2*R)).trans hu.1],
    by linarith [hu.2.trans (min_le_right L (s+2*R))]⟩
  have hp : 3/4*|u-s| ≤ |⟪F.center u - F.center s, F.tangent s⟫| := by
    rcases le_total s u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist ⊢
      refine le_trans ?_ (le_abs_self _)
      simpa only [tubeMap,map_zero,add_zero] using
        F.projected hR hs hu' h hdist (v:=0) (by simp; linarith) (c:=s) ⟨le_rfl,h⟩
    · rw [abs_sub_comm u s, abs_of_nonneg (sub_nonneg.mpr h)] at hdist ⊢
      rw [← neg_sub (F.center s), inner_neg_left, abs_neg]
      refine le_trans ?_ (le_abs_self _)
      simpa only [tubeMap,map_zero,add_zero] using
        F.projected hR hu' hs h hdist (v:=0) (by simp; linarith) (c:=s) ⟨h,le_rfl⟩
  have hsplit : ⟪F.center u - F.center s, F.tangent s⟫ =
      ⟪F.center u-Y,F.tangent s⟫ + ⟪Y-X,F.tangent s⟫ := by
    have ho : ⟪F.normal s v,F.tangent s⟫ = 0 := (real_inner_comm ..).trans (F.orthogonal s hs v)
    simp [X,tubeMap,inner_sub_left,inner_add_left,ho]
  have hstrict : |u-s| < 2*R := by
    rw [hsplit] at hp
    have hh := hp.trans (abs_add_le ..)
    have h₁ := abs_real_inner_le_norm (F.center u-Y) (F.tangent s)
    have h₂ := abs_real_inner_le_norm (Y-X) (F.tangent s)
    rw [F.unit s hs, mul_one] at h₁ h₂
    change ‖Y-X‖ < R/2 at hnear
    linarith
  have bounds := abs_lt.mp hstrict
  have horth := F.perpendicular_at_min hu hu' hmin
    (fun h => max_lt (lt_of_le_of_ne hu'.1 (Ne.symm h)) (by linarith [bounds.1]))
    (fun h => lt_min (lt_of_le_of_ne hu'.2 h) (by linarith [bounds.2]))
    (hcap t ht w (by linarith))
  obtain ⟨v',hv'⟩ := F.spans_normal u hu' _ horth
  have hv'n : ‖v'‖ ≤ R := by rw [← F.isometry u hu' v', hv', norm_sub_rev]; linarith
  have hp' : F.tubeMap u v' = Y := by simp [tubeMap,hv']
  have he : (u,v') = (t,w) := hinj (x₁:=(u,v')) (x₂:=(t,w))
    ⟨hu',by simpa using hv'n⟩ ⟨ht,by simpa using (show ‖w‖ ≤ R by linarith)⟩ hp'
  have hut : u = t := congrArg Prod.fst he
  rwa [← hut]

/-- Lemma 2.1 for the closed embedded tube, including its end caps. -/
theorem tube_metric_lower (hR : 0 < R) (hcap : F.CapPlanes)
    (hinj : InjOn (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2) (ClosedDiskDomain (L:=L) (R:=R)))
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {v w : Space 2}
    (hv : ‖v‖ ≤ 2/5*R) (hw : ‖w‖ ≤ 2/5*R) :
    min (R/2) (Real.sqrt (9/16*(t-s)^2 + ‖w-v‖^2)) ≤ ‖F.tubeMap t w - F.tubeMap s v‖ := by
  by_cases h : R/2 ≤ ‖F.tubeMap t w - F.tubeMap s v‖
  · exact min_le_of_left_le h
  apply min_le_of_right_le
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  have hclose := abs_lt.mp (F.localize hR hcap hinj hs ht hv hw (lt_of_not_ge h))
  rcases le_total s t with h | h
  · exact F.short_parameter hR hs ht h hclose.2.le hv hw
  · rw [norm_sub_rev, norm_sub_rev (F.tubeMap t w), ← neg_sub s t, neg_sq]
    exact F.short_parameter hR ht hs h (by linarith [hclose.1]) hw hv

/-- Slab formulation for the stage constructor: the box containment and end
planes in (I1), (I3) imply the cap inequalities in the metric theorem. -/
theorem tube_metric_lower_of_slab (hR : 0 < R)
    (hinj : InjOn (fun p : ℝ × Space 2 => F.tubeMap p.1 p.2) (ClosedDiskDomain (L:=L) (R:=R)))
    (hbox : ∀ s ∈ Icc 0 L, ∀ v : Space 2, ‖v‖ ≤ R → F.tubeMap s v 0 ∈ Icc 0 1)
    (h0 : F.center 0 0 = 0) (hL : F.center L 0 = 1)
    (ht0 : F.tangent 0 = !₂[1,0,0]) (htL : F.tangent L = !₂[1,0,0])
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {v w : Space 2}
    (hv : ‖v‖ ≤ 2/5*R) (hw : ‖w‖ ≤ 2/5*R) :
    min (R/2) (Real.sqrt (9/16*(t-s)^2 + ‖w-v‖^2)) ≤ ‖F.tubeMap t w - F.tubeMap s v‖ :=
  F.tube_metric_lower hR (F.capPlanes_of_slab hbox h0 hL ht0 htL) hinj hs ht hv hw

end Shortcut.BishopFrame
