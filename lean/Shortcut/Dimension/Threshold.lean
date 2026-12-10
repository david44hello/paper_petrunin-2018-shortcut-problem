/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # The small-continuum step of the metric threshold -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Metric MeasureTheory
open scoped Topology NNReal ENNReal

variable {X : Type*} [MetricSpace X]

/-- A connected component of a closed ball in a compact continuum reaches
the sphere whenever the ball omits a point of the continuum. -/
theorem continuum_reaches_sphere [CompactSpace X] [PreconnectedSpace X]
    (x : X) {r : ℝ} (hr : 0 ≤ r) (hout : ∃ y : X, r < dist y x) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ x ∈ C ∧ C ⊆ closedBall x r ∧
      ∃ z ∈ C, dist z x = r := by
  classical
  let F := closedBall x r
  have hF : IsClosed F := isClosed_closedBall
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let x' : F := ⟨x, mem_closedBall_self hr⟩
  let C := connectedComponent x'
  have hxC : x' ∈ C := mem_connectedComponent
  refine ⟨Subtype.val '' C, isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, ⟨x',hxC,rfl⟩,
    (fun _ ⟨z,_,hz⟩ => hz ▸ z.property), ?_⟩
  by_contra! hmiss
  let S : Set F := Subtype.val ⁻¹' sphere x r
  have hS : IsCompact S := (isClosed_sphere.preimage continuous_subtype_val).isCompact
  have hd : Disjoint S C := disjoint_left.mpr fun z hz hc =>
    hmiss z.val ⟨z,hc,rfl⟩ (show dist z.val x = r from hz)
  change Disjoint S (connectedComponent x') at hd
  rw [connectedComponent_eq_iInter_isClopen] at hd
  obtain ⟨s,hs⟩ := hS.elim_finite_subfamily_closed _
    (fun i : {V : Set F // IsClopen V ∧ x' ∈ V} => i.2.1.isClosed) hd
  let V : Set F := ⋂ i ∈ s, i.val
  have hV : IsClopen V := isClopen_biInter_finset fun i _ => i.2.1
  have hxV : x' ∈ V := mem_iInter₂.mpr fun i _ => i.2.2
  have hball : Subtype.val '' V ⊆ ball x r := by
    rintro _ ⟨z,hz,rfl⟩
    exact lt_of_le_of_ne z.property (fun he => disjoint_left.mp hs he hz)
  obtain ⟨O,hO,heq⟩ := isOpen_induced_iff.mp hV.isOpen
  have him : Subtype.val '' V = O ∩ ball x r := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨show v ∈ Subtype.val ⁻¹' O from heq ▸ hv, hball ⟨v,hv,rfl⟩⟩
    · rintro ⟨hz,hb⟩
      exact ⟨⟨z,ball_subset_closedBall hb⟩, heq ▸ hz,rfl⟩
  have hopen : IsOpen (Subtype.val '' V) := him ▸ hO.inter isOpen_ball
  have hcl : IsClosed (Subtype.val '' V) :=
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hfull := (IsClopen.eq_univ ⟨hcl,hopen⟩ ⟨x,x',hxV,rfl⟩)
  obtain ⟨y,hy⟩ := hout
  exact (not_lt_of_ge hy.le) (hball (hfull ▸ mem_univ y))

/-- If a Lipschitz observable is constant on every sufficiently small subcontinuum,
its variation on a Hausdorff-two-null continuum is zero. The proof covers a planar
rectangle by distance-coordinate images instead of integrating over level sets. -/
theorem constant_of_small_continua [CompactSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (hnull : μH[2] (univ : Set X) = 0)
    (f : X → ℝ) (hf : LipschitzWith 1 f) {e : ℝ} (he : 0 < e)
    (hflat : ∀ C : Set X, IsCompact C → IsConnected C → diam C < e →
      ∀ x ∈ C, ∀ y ∈ C, f x = f y) (p q : X) : f p = f q := by
  classical
  suffices h : ∀ a b : X, ¬ f a < f b from le_antisymm (le_of_not_gt (h q p)) (le_of_not_gt (h p q))
  intro a b hab
  have hab' : a ≠ b := fun h => (h ▸ hab).false
  let r := min e (dist a b) / 4
  have hr : 0 < r := div_pos (lt_min he (dist_pos.mpr hab')) (by norm_num)
  have hre : 2*r < e := by dsimp [r]; linarith [min_le_left e (dist a b)]
  have hrd : 2*r < dist a b := by dsimp [r]; linarith [min_le_right e (dist a b), dist_pos.mpr hab']
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense X
  let _ : Countable D := hDc.to_subtype
  let G (z : D) (x : X) : ℝ × ℝ := (f x, dist x z.val)
  have hG (z : D) : LipschitzWith 1 (G z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [G, Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
    exact ⟨by simpa using hf.dist_le_mul x y, by simpa [Real.dist_eq] using abs_dist_sub_le x y z.val⟩
  have hz (z : D) : volume (range (G z)) = 0 := by
    have h := (hG z).hausdorffMeasure_image_le (d := 2) (by norm_num) (univ : Set X)
    simpa [hnull] using h
  let R := Ioo (f a) (f b) ×ˢ Ioo (r/4) (r/2)
  have hsub : R ⊆ ⋃ z : D, range (G z) := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      hf.continuous.continuousOn (show t ∈ Icc (f a) (f b) from ⟨ht.1.le,ht.2.le⟩)
    have hout : ∃ y : X, r < dist y x := by
      by_contra! h
      linarith [dist_triangle_right a b x, h a, h b]
    obtain ⟨C,hCc,hC,hxC,hCB,y,hyC,hy⟩ := continuum_reaches_sphere x hr.le hout
    obtain ⟨z,hzD,hxz⟩ := hDd.exists_dist_lt x (by linarith : 0 < r/4)
    have hyz : r/2 ≤ dist y z := by linarith [dist_triangle_right y x z]
    obtain ⟨w,hw,hwv⟩ := hC.2.intermediate_value hxC hyC (f := fun u => dist u z)
      (continuous_id.dist continuous_const).continuousOn
      (show v ∈ Icc (dist x z) (dist y z) from ⟨hxz.le.trans hv.1.le,hv.2.le.trans hyz⟩)
    have hdiam := (diam_mono hCB isBounded_closedBall).trans_lt ((diam_closedBall hr.le).trans_lt hre)
    exact mem_iUnion.mpr ⟨⟨z,hzD⟩,w,Prod.ext ((hflat C hCc hC hdiam w hw x hxC).trans hx) hwv⟩
  have hzero := measure_mono_null hsub (measure_iUnion_null hz)
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hne : R.Nonempty := (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr (by linarith))
  exact (hR.measure_pos volume hne).ne' hzero

/-- A finite chain of paid metric jumps and free passages inside small subcontinua.
Its last index records exactly the sum of the paid distances. -/
inductive SmallChain (e : ℝ) (p : X) : X → ℝ → Prop
  | start : SmallChain e p p 0
  | jump {x s} (h : SmallChain e p x s) (y : X) : SmallChain e p y (s + dist x y)
  | inside {x s} (h : SmallChain e p x s) (C : Set X) (hc : IsCompact C) (hn : IsConnected C)
      (hd : diam C < e) (hx : x ∈ C) {y : X} (hy : y ∈ C) : SmallChain e p y s

private theorem SmallChain.nonneg {e s : ℝ} {p x : X} (h : SmallChain e p x s) : 0 ≤ s := by
  induction h with
  | start => rfl
  | jump _ _ ih => exact add_nonneg ih dist_nonneg
  | inside _ _ _ _ _ _ _ ih => exact ih

/-- On a Hausdorff-two-null continuum the single-step chain cost vanishes
at every positive mesh, uniformly in the sense of arbitrarily small total cost. -/
theorem exists_smallChain [CompactSpace X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (hnull : μH[2] (univ : Set X) = 0) (p q : X) {e η : ℝ} (he : 0 < e) (hη : 0 < η) :
    ∃ s < η, SmallChain e p q s := by
  let costs (x : X) := {s | SmallChain e p x s}
  let f (x : X) := sInf (costs x)
  have hb (x : X) : BddBelow (costs x) := ⟨0,fun _ h => SmallChain.nonneg h⟩
  have hn (x : X) : (costs x).Nonempty := ⟨_,SmallChain.start.jump x⟩
  have le_cost {x s} (hs : SmallChain e p x s) : f x ≤ s := csInf_le (hb x) hs
  have hdiff (x y : X) : f y - dist x y ≤ f x := by
    apply le_csInf (hn x)
    intro s hs
    linarith [le_cost ((show SmallChain e p x s from hs).jump y)]
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul, Real.dist_eq, abs_le]
    constructor <;> linarith [hdiff x y, hdiff y x, dist_comm y x]
  have free (C : Set X) (hc : IsCompact C) (hnC : IsConnected C) (hd : diam C < e)
      (x : X) (hx : x ∈ C) (y : X) (hy : y ∈ C) : f x ≤ f y := by
    apply le_csInf (hn y)
    intro s hs
    exact le_cost ((show SmallChain e p y s from hs).inside C hc hnC hd hy hx)
  have hpq := constant_of_small_continua hnull f hf he (fun C hc hconn hd x hx y hy =>
    le_antisymm (free C hc hconn hd x hx y hy) (free C hc hconn hd y hy x hx)) p q
  have hq : f q ≤ 0 := hpq ▸ le_cost SmallChain.start
  obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt (hn q) (lt_of_le_of_lt hq hη)
  exact ⟨s,hlt,hs⟩

/-- Ambient Hausdorff nullity gives the small-chain conclusion inside *each*
subcontinuum, with all free passages confined to that subcontinuum. -/
theorem subcontinuum_smallChain [MeasurableSpace X] [BorelSpace X]
    {K C : Set X} (hK : μH[2] K = 0) (hsub : C ⊆ K) (hc : IsCompact C) (hn : IsConnected C)
    (p q : C) {e η : ℝ} (he : 0 < e) (hη : 0 < η) :
    ∃ s < η, SmallChain e p q s := by
  let _ := isCompact_iff_compactSpace.mp hc
  let _ := isPreconnected_iff_preconnectedSpace.mp hn.isPreconnected
  have hnull : μH[2] (univ : Set C) = 0 := by
    rw [← (isometry_subtype_coe : Isometry ((↑) : C → X)).hausdorffMeasure_image
      (Or.inl (by norm_num : (0:ℝ) ≤ 2)), image_univ, Subtype.range_coe]
    exact measure_mono_null hsub hK
  exact exists_smallChain hnull p q he hη

end Shortcut
