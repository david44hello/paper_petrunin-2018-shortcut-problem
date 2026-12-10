/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.LimitBound
public import Shortcut.Tube.FramedShortChord
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # End caps and short chords for arclength realizations of the actual stages -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped RealInnerProductSpace unitInterval

private theorem end_direction {L R : ℝ} (F : BishopFrame L R) {s : ℝ} (hs : s ∈ Icc 0 L)
    (hn : ∀ v, (F.normal s v) 0 = 0) (forward : 0 ≤ F.tangent s 0) :
    F.tangent s = !₂[1,0,0] := by
  let T := F.tangent s
  let E : Space 3 := !₂[1,0,0]
  have hET : ⟪E,T⟫ = T 0 := by simp [E,PiLp.inner_apply,Fin.sum_univ_succ]
  have hTT : ⟪T,T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖T‖=1 from F.unit s hs]; norm_num
  have perp : ⟪E - T 0 • T,T⟫ = 0 := by rw [inner_sub_left,real_inner_smul_left,hET,hTT]; ring
  obtain ⟨v,hv⟩ := F.spans_normal s hs _ perp
  have eq := congrArg (fun z : Space 3 => z 0) hv
  change (F.normal s v) 0 = 1 - T 0 * T 0 at eq
  rw [hn] at eq
  have h1 : T 0 = 1 := by nlinarith only [eq,forward]
  have unit := congrArg (· ^ 2) (F.unit s hs)
  change ‖T‖^2 = (1:ℝ)^2 at unit
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,h1] at unit
  have h2 : T 1 = 0 := by nlinarith only [unit,sq_nonneg (T 2)]
  have h3 : T 2 = 0 := by nlinarith only [unit,sq_nonneg (T 1)]
  change T = _
  ext i
  fin_cases i <;> simp [h1,h2,h3]

/-- The end disks lie in the two supporting planes. The arclength curve
inside the slab points forward at both ends by one-sided extremality. -/
theorem stage_caps_of_frame (g : Regime) (k : ℕ) (F : FramedRun (radius g k) (stagePath g k)) :
    F.frame.CapPlanes := by
  let R := radius g k
  have hp := F.pos
  have hzero (v : Space 2) : F.frame.tubeMap 0 v 0 = 0 := by
    have h := congrArg (fun z : Space 3 => z 0) (F.realizes v 0).symm
    have ep : stagePath g k v 0 0 = 0 := congrArg (fun z : Space 3 => z 0) (stagePath g k v).source
    simpa only [F.clock.source,ep] using h
  have hone (v : Space 2) : F.frame.tubeMap F.length v 0 = 1 := by
    have h := congrArg (fun z : Space 3 => z 0) (F.realizes v 1).symm
    have ep : stagePath g k v 1 0 = 1 := congrArg (fun z : Space 3 => z 0) (stagePath g k v).target
    simpa only [F.clock.target,ep] using h
  have c0 : F.frame.center 0 0 = 0 := by simpa [BishopFrame.tubeMap] using hzero 0
  have c1 : F.frame.center F.length 0 = 1 := by simpa [BishopFrame.tubeMap] using hone 0
  have box {s : ℝ} (hs : s ∈ Icc 0 F.length) (v : Space 2) (hv : ‖v‖ ≤ R) :
      F.frame.tubeMap s v 0 ∈ Icc 0 1 := by
    have iv := intermediate_value_Icc (show (0:I) ≤ 1 from bot_le) F.clock.continuous.continuousOn
    obtain ⟨t,_,ht⟩ := iv (by simpa using hs)
    rw [← ht]
    rw [← F.realizes]
    have h : stagePath g k v t ∈ stageTube g k := ⟨v,hv,t,rfl⟩
    have nested := antitone_nat_of_succ_le (stageTube_nested g)
    have hbase := nested (Nat.zero_le k) h
    obtain ⟨w,_,u,hw⟩ := hbase
    rw [← hw]
    change (xyz ((Path.segment ((0:ℝ),basePort w) (1,basePort w)) u)) 0 ∈ Icc 0 1
    simp [Path.segment_apply,AffineMap.lineMap_apply_module,xyz]
  have center {s : ℝ} (hs : s ∈ Icc 0 F.length) : F.frame.center s 0 ∈ Icc 0 1 := by
    simpa [BishopFrame.tubeMap] using box hs 0 (by simpa using (radius_pos g k).le)
  let h : ℝ → ℝ := fun t => F.frame.center t 0
  have der (s) (hs : s ∈ Icc 0 F.length) : HasDerivAt h (F.frame.tangent s 0) s :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (0:Fin 3)).hasFDerivAt.comp_hasDerivAt s (F.frame.center_deriv s hs)
  have low : IsMinOn h (Icc 0 F.length) 0 := fun _ hs => c0.trans_le (center hs).1
  have high : IsMaxOn h (Icc 0 F.length) F.length := fun _ hs => (center hs).2.trans_eq c1.symm
  have zl := left_mem_Icc.mpr hp.le
  have ol := right_mem_Icc.mpr hp.le
  have pos := low.isLocalMinOn.hasFDerivWithinAt_nonneg (der 0 zl).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc ..).segment_subset zl ol))
  have pos' := high.isLocalMaxOn.hasFDerivWithinAt_nonpos (der F.length ol).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc ..).segment_subset ol zl))
  change 0 ≤ (F.length-0)*F.frame.tangent 0 0 at pos
  change (0-F.length)*F.frame.tangent F.length 0 ≤ 0 at pos'
  have dir0 : 0 ≤ F.frame.tangent 0 0 := nonneg_of_mul_nonneg_right (by simpa using pos) hp
  have dir1 : 0 ≤ F.frame.tangent F.length 0 := nonneg_of_mul_nonneg_right (by linarith only [pos']) hp
  apply F.frame.capPlanes_of_slab (fun _ hs v hv => box hs v hv) c0 c1
  · apply end_direction _ zl _ dir0
    intro v
    simpa [BishopFrame.tubeMap,PiLp.add_apply,c0] using hzero v
  · apply end_direction _ ol _ dir1
    intro v
    simpa [BishopFrame.tubeMap,PiLp.add_apply,c1] using hone v

/-- An arclength realization and wide-disk injectivity discharge the
geometric input of the explicit limit theorem. -/
theorem diskSeparation_of_wide_frame (g : Regime) (k : ℕ) (F : FramedRun (radius g k) (stagePath g k))
    (inj : InjectiveRun (Metric.closedBall 0 (7*radius g k/2)) (stagePath g k)) :
    DiskSeparation g k := by
  have hr := radius_pos g k
  have wide {v : Space 2} (hv : ‖v‖ ≤ radius g k) : v ∈ Metric.closedBall 0 (7*radius g k/2) := by
    rw [Metric.mem_closedBall,dist_zero_right]; linarith
  refine ⟨fun v w s t hv hw h => (inj (wide hv) (wide hw) s t h).1,?_⟩
  intro v w s t hv hw h u hu
  have time : u ∈ Icc (0:ℝ) 1 := (convex_Icc 0 1).ordConnected.uIcc_subset s.property t.property hu
  let j : I := ⟨u,time⟩
  have hj : j ∈ uIcc t s := by
    rw [uIcc_comm]; exact mem_uIcc.mpr (mem_uIcc.mp hu)
  have close := F.short_chord hr.le (stage_caps_of_frame g k F) inj hw hv ((dist_comm _ _).le.trans h.le) hj
  have proj := PiLp.dist_apply_le (stagePath g k 0 j) (stagePath g k w t) (0:Fin 3)
  rw [Real.dist_eq] at proj
  change |(stagePath g k 0).extend u 0 - (stagePath g k w t) 0| ≤ _
  rw [Path.extend_apply _ time]
  linarith only [proj,close,hr]

end Shortcut.Tube
