/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.StageFrameCap
public import Shortcut.Tube.WideInjectivity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Closed embedded Bishop tubes with C¹,¹ centerlines -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval NNReal

variable {g : Regime} {k : ℕ} (F : FramedRun (radius g k) (stagePath g k))

theorem center_regular : ContDiffOn ℝ 1 F.frame.center (Icc 0 F.length) ∧
    LipschitzOnWith ⟨1/(4*radius g k),by positivity [radius_pos g k]⟩
      (derivWithin F.frame.center (Icc 0 F.length)) (Icc 0 F.length) := by
  have unique := uniqueDiffOn_Icc F.pos
  have deriv : EqOn (derivWithin F.frame.center (Icc 0 F.length)) F.frame.tangent (Icc 0 F.length) :=
    fun t ht => (F.frame.center_deriv t ht).hasDerivWithinAt.derivWithin (unique t ht)
  refine ⟨(contDiffOn_one_iff_derivWithin unique).mpr ⟨fun t ht =>
    (F.frame.center_deriv t ht).differentiableAt.differentiableWithinAt,
    F.frame.tangent_cont.congr deriv⟩,?_⟩
  intro x hx y hy
  simpa only [deriv hx,deriv hy] using (F.frame.tangent_lipschitz (radius_pos g k)) hx hy

def diskDomain := Icc 0 F.length ×ˢ Metric.closedBall (0 : Space 2) (radius g k)

theorem tubeMap_image :
    (fun z : ℝ × Space 2 => F.frame.tubeMap z.1 z.2) '' diskDomain F = stageTube g k := by
  ext y
  constructor
  · rintro ⟨⟨s,v⟩,⟨hs,hv⟩,rfl⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from bot_le)
      F.clock.continuous.continuousOn (by simpa using hs)
    refine ⟨v,by simpa using hv,t,?_⟩
    rw [F.realizes,ht]
  · rintro ⟨v,hv,t,rfl⟩
    exact ⟨(F.clock t,v),⟨F.clock_range t,by simpa using hv⟩,(F.realizes v t).symm⟩

/-- The homeomorphism identifies each point with its arclength and its two
normal coordinates, including the lateral boundary and both end disks. -/
def diskHomeomorph : (diskDomain F) ≃ₜ stageTube g k := by
  let φ (z : ℝ × Space 2) := F.frame.tubeMap z.1 z.2
  have hcont : ContinuousOn φ (diskDomain F) := by
    have h₁ : ContinuousOn F.frame.center (Icc 0 F.length) :=
      fun x hx => (F.frame.center_deriv x hx).continuousAt.continuousWithinAt
    have hm : MapsTo Prod.fst (diskDomain F) (Icc 0 F.length) := fun _ h => h.1
    exact (h₁.comp continuous_fst.continuousOn hm).add
      ((F.frame.normal_cont.comp continuous_fst.continuousOn hm).clm_apply continuous_snd.continuousOn)
  have wide : diskDomain F ⊆ BishopFrame.ClosedDiskDomain (L:=F.length) (R:=7*radius g k/2) := by
    intro z hz
    exact ⟨hz.1,Metric.closedBall_subset_closedBall (by linarith [radius_pos g k]) hz.2⟩
  have inj : InjOn φ (diskDomain F) := (F.frame_injective _ (stage_wide_injective g k)).mono wide
  have eq : φ '' diskDomain F = stageTube g k := tubeMap_image F
  let f (z : diskDomain F) : stageTube g k := ⟨φ z,eq ▸ mem_image_of_mem _ z.property⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have sur : Function.Surjective f := by
    intro y
    have hy : y.val ∈ φ '' diskDomain F := by rw [eq]; exact y.property
    obtain ⟨z,hz,he⟩ := hy
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hcomp : IsCompact (diskDomain F) := isCompact_Icc.prod (isCompact_closedBall ..)
  let _ : CompactSpace (diskDomain F) := isCompact_iff_compactSpace.mp hcomp
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f
    ⟨fun a b h => Subtype.ext (inj a.property b.property (congrArg Subtype.val h)),sur⟩) hf

end Shortcut.Tube
