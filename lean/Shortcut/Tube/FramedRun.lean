/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.FrameJoin
public import Shortcut.Tube.TurnProgress

/-! # Matching a family of paths to one arclength-parametrized normal frame -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

variable {a b c : Space 2 → Space 3}

/-- Each offset path uses the same increasing centerline arclength clock. -/
structure FramedRun (R : ℝ) (P : ∀ v : Space 2, Path (a v) (b v)) where
  length : ℝ
  pos : 0 < length
  frame : BishopFrame length R
  clock : Path (0:ℝ) length
  strict : StrictMono clock
  realizes : ∀ v t, P v t = frame.tubeMap (clock t) v

namespace FramedRun
variable {R : ℝ} {P : ∀ v : Space 2, Path (a v) (b v)} {Q : ∀ v : Space 2, Path (b v) (c v)}

theorem clock_range (F : FramedRun R P) (t : I) : F.clock t ∈ Icc 0 F.length := by
  have l := F.strict.monotone (show (0:I) ≤ t from bot_le)
  have h := F.strict.monotone (show t ≤ (1:I) from le_top)
  simpa using And.intro l h

theorem joint_frames (F : FramedRun R P) (G : FramedRun R Q) :
    F.frame.center F.length = G.frame.center 0 ∧ F.frame.normal F.length = G.frame.normal 0 := by
  have e (v : Space 2) : F.frame.tubeMap F.length v = G.frame.tubeMap 0 v := by
    simpa using ((F.realizes v 1).symm.trans ((P v).target.trans ((Q v).source.symm.trans (G.realizes v 0))))
  have ec : F.frame.center F.length = G.frame.center 0 := by simpa [BishopFrame.tubeMap] using e 0
  refine ⟨ec,ContinuousLinearMap.ext fun v => ?_⟩
  have this := e v
  simpa [BishopFrame.tubeMap,ec] using this

def shiftClock (L : ℝ) (G : FramedRun R Q) : Path L (L+G.length) where
  toFun t := L+G.clock t
  continuous_toFun := continuous_const.add G.clock.continuous
  source' := by simp
  target' := by simp

/-- At a common end disk, equality of all offset endpoints identifies both
normal columns. Agreement of the center tangents is the remaining join test. -/
def trans (F : FramedRun R P) (G : FramedRun R Q) (ht : F.frame.tangent F.length = G.frame.tangent 0) :
    FramedRun R (fun v => (P v).trans (Q v)) where
  length := F.length+G.length
  pos := add_pos F.pos G.pos
  frame := F.frame.join G.frame F.pos.le G.pos.le (joint_frames F G).1 ht (joint_frames F G).2
  clock := F.clock.trans (shiftClock F.length G)
  strict := RoundedTurn.strictMono_trans F.strict (fun s t h => by
    change F.length + G.clock s < F.length + G.clock t
    linarith [G.strict h])
  realizes := by
    intro v t
    simp only [Path.trans_apply]
    split
    · rename_i h
      let τ : I := ⟨2*t,⟨by linarith [t.2.1],by linarith⟩⟩
      change P v τ = BishopFrame.joinAt _ F.frame.center G.frame.center (F.clock τ) +
        BishopFrame.joinAt _ F.frame.normal G.frame.normal (F.clock τ) v
      rw [BishopFrame.joinAt_left (joint_frames F G).1 (F.clock_range τ).2,
        BishopFrame.joinAt_left (joint_frames F G).2 (F.clock_range τ).2]
      exact F.realizes v τ
    · rename_i h
      let τ : I := ⟨2*t-1,⟨by linarith [lt_of_not_ge h],by linarith [t.2.2]⟩⟩
      have hn : ¬ F.length + G.clock τ < F.length := by linarith [(G.clock_range τ).1]
      change Q v τ = BishopFrame.joinAt _ F.frame.center G.frame.center (F.length+G.clock τ) +
        BishopFrame.joinAt _ F.frame.normal G.frame.normal (F.length+G.clock τ) v
      simpa [BishopFrame.joinAt,hn,BishopFrame.tubeMap] using G.realizes v τ

end FramedRun
end Shortcut.Tube
