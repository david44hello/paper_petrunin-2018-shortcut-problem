/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.BendPairInduction
public import Shortcut.Tube.MixedVisitInduction
public import Shortcut.Tube.FrameInitial
public import Shortcut.Tube.InjectiveRun

/-! # Global injectivity of the constructed tubes on enlarged closed disks -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- Induction over the actual normalized traversals. Both time and normal
coordinate are unique on the closed disk of radius 7/2 times the stage radius. -/
theorem stage_wide_injective (g : Regime) (k : ℕ) :
    InjectiveRun (Metric.closedBall 0 (7*radius g k/2)) (stagePath g k) := by
  induction k with
  | zero =>
    intro v _ w _ s t hit
    have h := hit
    rw [(stageZeroFramed g).realizes,(stageZeroFramed g).realizes] at h
    have eqp : ((s:ℝ),v)=((t:ℝ),w) := baseFrame_injective g h
    obtain ⟨hs,hw⟩ := Prod.mk.inj eqp
    exact ⟨Subtype.ext hs,hw⟩
  | succ k ih =>
    have parent (v w : Space 2) (s t : I) (hv : ‖v‖ ≤ radius g k) (hw : ‖w‖ ≤ radius g k)
        (hit : stagePath g k v s=stagePath g k w t) : s=t :=
      (ih (by simpa using (show ‖v‖ ≤ 7*radius g k/2 by linarith [radius_pos g k]))
        (by simpa using (show ‖w‖ ≤ 7*radius g k/2 by linarith [radius_pos g k])) s t hit).1
    intro v hv w hw s t hit
    have hv' : ‖v‖ ≤ 7/2*radius g (k+1) := by
      rw [Metric.mem_closedBall,dist_zero_right] at hv; linarith
    have hw' : ‖w‖ ≤ 7/2*radius g (k+1) := by
      rw [Metric.mem_closedBall,dist_zero_right] at hw; linarith
    obtain ⟨⟨a,p⟩,ha,i,hsi⟩ := stagePieces_cover g (k+1) s
    obtain ⟨⟨b,q⟩,hb,j,htj⟩ := stagePieces_cover g (k+1) t
    change a.time i=s at hsi
    change b.time j=t at htj
    subst s; subst t
    cases p with
    | rod P x y =>
      cases q with
      | rod Q x' y' =>
        exact same_time_on_rods g (k+1) ⟨a,P,x,y,i,ha,rfl⟩ ⟨b,Q,x',y',j,hb,rfl⟩ hv' hw' hit
      | bend f =>
        have h := stage_mixed_unique_time g k parent hb ha j i hw' hv' hit.symm
        exact ⟨h.1.symm,h.2.symm⟩
    | bend e =>
      cases q with
      | rod Q x' y' => exact stage_mixed_unique_time g k parent ha hb i j hv' hw' hit
      | bend f => exact bend_bend_wide_step g k parent e f a b ha hb hv' hw' hit

/-- Ordinary-radius uniqueness of disk times, as used by the across-stage
shortcut induction. -/
theorem stage_disk_time_unique (g : Regime) (k : ℕ) (v w : Space 2) (s t : I)
    (hv : ‖v‖ ≤ radius g k) (hw : ‖w‖ ≤ radius g k)
    (hit : stagePath g k v s=stagePath g k w t) : s=t :=
  (stage_wide_injective g k
    (by simpa using (show ‖v‖ ≤ 7*radius g k/2 by linarith [radius_pos g k]))
    (by simpa using (show ‖w‖ ≤ 7*radius g k/2 by linarith [radius_pos g k])) s t hit).1


end Shortcut.Tube
