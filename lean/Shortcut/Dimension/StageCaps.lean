/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.StageContinuity
public import Shortcut.Dimension.Nested

/-! # Persistent end caps for the explicit finite routings -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set Metric

private def disk (g : Regime) (k : ℕ) : Set (Space 2) := closedBall 0 (radius g k)

private theorem label_into_disk (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1)
    {off : ℝ} (hoff : |off| ≤ 10) :
    MapsTo (label g k j off) (disk g (k+1)) (disk g k) := by
  intro v hv
  have hv' : ‖v‖ ≤ radius g (k+1) := by simpa [disk] using hv
  have hp := gridPoint_inside g k j hj hoff
  change ‖point g k j off + signedVec (trackSigns (width g k) j) v - 0‖ ≤ _
  rw [sub_zero]
  apply (norm_add_le ..).trans
  rw [norm_signedVec]
  change ‖point g k j off‖ < _ at hp
  linarith [radius_contract g k, radius_pos g (k+1)]

/-- Left and right face cylinders are indexed by the two ports of the exact itinerary. -/
private def capPort (g : Regime) (k : ℕ) (right : Bool) : Port :=
  if right then (stages g k).exitPort else (stages g k).entry

private def cap (g : Regime) (k : ℕ) (right : Bool) := capPort g k right '' disk g k

private theorem cap_nested (g : Regime) (k : ℕ) (b : Bool) : cap g (k+1) b ⊆ cap g k b := by
  rintro x ⟨v,hv,rfl⟩
  cases b with
  | false => exact ⟨_,label_into_disk g k 0 (by omega) (off := -10) (by norm_num) hv,rfl⟩
  | true => exact ⟨_,label_into_disk g k (lastIndex (multiplicity g k) 0) (by rw [lastIndex_eq]; omega)
      (off := 10) (by norm_num) hv,rfl⟩

private theorem cap_limit (g : Regime) (b : Bool) : (⋂ k, cap g k b).Nonempty := by
  have hc (k) : IsCompact (cap g k b) :=
    (isCompact_closedBall _ _).image (capPort g k b).continuous
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => cap_nested g k b)
    (fun k => ⟨_,0,mem_closedBall_self (radius_pos g k).le,rfl⟩) (hc 0) (fun k => (hc k).isClosed)

private theorem cap_in_stage (g : Regime) (k : ℕ) (b : Bool) (v : Space 2) (hv : v ∈ cap g k b) :
    xyz ((if b then 1 else 0),v) ∈ stageTube g k := by
  obtain ⟨w,hw,rfl⟩ := hv
  refine ⟨w,by simpa [disk] using hw,?_⟩
  cases b with
  | false => exact ⟨0,(stagePath g k w).source⟩
  | true => exact ⟨1,(stagePath g k w).target⟩

/-- Both explicit stage sequences have common points on opposite faces. This uses
nesting of their end disks alone. -/
theorem explicit_limit_face_contacts (g : Regime) :
    ∃ p ∈ ⋂ k, stageTube g k, ∃ q ∈ ⋂ k, stageTube g k, p 0 = 0 ∧ q 0 = 1 := by
  obtain ⟨u,hu⟩ := cap_limit g false
  obtain ⟨v,hv⟩ := cap_limit g true
  exact ⟨xyz (0,u),mem_iInter.mpr (fun k => cap_in_stage g k false u (mem_iInter.mp hu k)),
    xyz (1,v),mem_iInter.mpr (fun k => cap_in_stage g k true v (mem_iInter.mp hv k)),rfl,rfl⟩

/-- Every explicit finite stage is connected. Each offset path meets the
connected entry disk, so joint reparametrization in the offset is unnecessary. -/
theorem explicit_stage_connected (g : Regime) (k : ℕ) : IsConnected (stageTube g k) := by
  let F := fun v : Space 2 => xyz (0,(stages g k).entry v)
  have hF : Continuous F := continuous_xyz.comp (continuous_const.prodMk (stages g k).entry.continuous)
  let D := F '' disk g k
  have hD : IsPreconnected D := (convex_closedBall _ (radius g k)).isPreconnected.image _ hF.continuousOn
  have hDsub : D ⊆ stageTube g k := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,by simpa [disk] using hv,0,(stagePath g k v).source⟩
  refine ⟨stageTube_nonempty g k,isPreconnected_of_forall (F 0) ?_⟩
  rintro y ⟨v,hv,t,rfl⟩
  let P := stagePath g k v
  have hvD : v ∈ disk g k := by simpa [disk] using hv
  have hvP : F v ∈ range P := ⟨0,P.source⟩
  refine ⟨D ∪ range P, union_subset hDsub (fun _ hy => ⟨v,hv,hy⟩),
    Or.inl ⟨0,mem_closedBall_self (radius_pos g k).le,rfl⟩,Or.inr ⟨t,rfl⟩,?_⟩
  exact hD.union (F v) ⟨v,hvD,rfl⟩ hvP (isPreconnected_range P.continuous)

open SweepGeometry
open scoped unitInterval

theorem explicit_stage_compact (g : Regime) (k : ℕ) : IsCompact (stageTube g k) := by
  have h : Joint (stagePath g k) := continuous_stagePath g k
  have he : stageTube g k = swept (stagePath g k) (disk g k) := by
    ext z
    simp [stageTube,swept,disk]
  rw [he]
  exact h.compact_swept _ (isCompact_closedBall ..)

private theorem stage_zero_cube (g : Regime) : stageTube g 0 ⊆ cube := by
  rintro _ ⟨v,hv,t,rfl⟩ i
  have hval (j : Fin 2) : |v j| ≤ 1/10000 := by
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j :
      |v j| ≤ ‖v‖).trans hv
  change xyz ((Path.segment ((0:ℝ),basePort v) (1,basePort v)) t) i ∈ Icc 0 1
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  fin_cases i
  · simp [xyz]
  · simp [xyz,basePort]
    constructor <;> nlinarith [(abs_le.mp (hval 0)).1,(abs_le.mp (hval 0)).2]
  · simp [xyz,basePort]
    constructor <;> nlinarith [(abs_le.mp (hval 1)).1,(abs_le.mp (hval 1)).2]

/-- The exact intersection of the explicit routed tubes is a continuum in
the unit cube and meets both faces, for either parameter schedule. -/
theorem explicit_nested_limit (g : Regime) :
    let K := ⋂ k, stageTube g k
    IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧ ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 := by
  obtain ⟨hc,hn⟩ := nested_continuum (explicit_stage_compact g) (stageTube_nested g)
    (explicit_stage_connected g)
  exact ⟨hc,hn,(iInter_subset _ 0).trans (stage_zero_cube g),explicit_limit_face_contacts g⟩

end Shortcut.Tube
