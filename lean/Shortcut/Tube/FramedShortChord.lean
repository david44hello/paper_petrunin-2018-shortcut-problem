/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.ShortChord
public import Shortcut.Tube.FramedRun
public import Shortcut.Tube.InjectiveRun

/-! # Short chords in the original time of an arclength-framed run -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.FramedRun
open Set
open scoped unitInterval
variable {a b : Space 2 → Space 3} {P : ∀ v, Path (a v) (b v)} {R : ℝ}

private lemma clock_onto (F : FramedRun R P) {s : ℝ} (hs : s ∈ Icc 0 F.length) :
    ∃ t : I, F.clock t = s := by
  have h := intermediate_value_Icc (show (0:I) ≤ 1 from bot_le) F.clock.continuous.continuousOn
  obtain ⟨t,_,ht⟩ := h (by simpa using hs)
  exact ⟨t,ht⟩

/-- The arclength clock transfers joint injectivity of the actual normalized
run to injectivity of its Bishop tube at the identical radius. -/
theorem frame_injective (F : FramedRun R P) (r : ℝ) (h : InjectiveRun (Metric.closedBall 0 r) P) :
    InjOn (fun z : ℝ × Space 2 => F.frame.tubeMap z.1 z.2)
      (BishopFrame.ClosedDiskDomain (L:=F.length) (R:=r)) := by
  rintro ⟨s,v⟩ ⟨hs,hv⟩ ⟨t,w⟩ ⟨ht,hw⟩ he
  obtain ⟨i,rfl⟩ := F.clock_onto hs
  obtain ⟨j,rfl⟩ := F.clock_onto ht
  have hh := h hv hw i j ((F.realizes v i).trans (he.trans (F.realizes w j).symm))
  exact Prod.ext (congrArg F.clock hh.1) hh.2

/-- The short-chord conclusion in normalized traversal time, with room in
the printed 20R bound. It suffices to prove one wide InjectiveRun invariant. -/
theorem short_chord (F : FramedRun R P) (hR : 0 ≤ R) (caps : F.frame.CapPlanes)
    (hinj : InjectiveRun (Metric.closedBall 0 (7*R/2)) P)
    {s t : I} {v w : Space 2} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (h : dist (P v s) (P w t) ≤ 5*R) {j : I} (hj : j ∈ uIcc s t) :
    dist (P 0 j) (P v s) ≤ 17*R/2 := by
  have hu : F.clock j ∈ uIcc (F.clock s) (F.clock t) := by
    rcases mem_uIcc.mp hj with h|h
    · exact mem_uIcc.mpr (Or.inl ⟨F.strict.monotone h.1,F.strict.monotone h.2⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨F.strict.monotone h.1,F.strict.monotone h.2⟩)
  rw [F.realizes,F.realizes] at h
  have hh := F.frame.shortChord_of_wide_injective hR caps (F.frame_injective _ hinj)
    (F.clock_range s) (F.clock_range t) hv hw h hu
  simpa [F.realizes,BishopFrame.tubeMap] using hh

/-- The height bound with the orientation and constant used in DiskSeparation. -/
theorem short_chord_height (F : FramedRun R P) (hR : 0 ≤ R) (caps : F.frame.CapPlanes)
    (hinj : InjectiveRun (Metric.closedBall 0 (7*R/2)) P)
    {s t : I} {v w : Space 2} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (h : dist (P v s) (P w t) < 5*R) {j : I} (hj : j ∈ uIcc s t) :
    |P 0 j 0 - P w t 0| ≤ 20*R := by
  rw [dist_comm] at h
  rw [uIcc_comm] at hj
  have hh := F.short_chord hR caps hinj hw hv h.le hj
  exact (PiLp.dist_apply_le (P 0 j) (P w t) 0).trans (hh.trans (by linarith))

end Shortcut.Tube.FramedRun
