/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing
public import Shortcut.Tube.FramedRun

/-! # Directed tangent certificates for joining the routed families -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open scoped unitInterval

def axial (side : ℝ) : Space 3 := !₂[side,0,0]

/-- A framed path family with the specified incoming and outgoing axial tangents. -/
structure AxialRun {a b : Space 2 → Space 3} (R : ℝ) (P : ∀ v, Path (a v) (b v))
    (entrySide exitSide : ℝ) where
  run : FramedRun R P
  entry : run.frame.tangent 0 = axial entrySide
  exit : run.frame.tangent run.length = axial exitSide

namespace AxialRun
variable {a b c : Space 2 → Space 3} {P : ∀ v, Path (a v) (b v)} {Q : ∀ v, Path (b v) (c v)}
    {R i j k : ℝ}

/-- The common axial tangent glues both frames; equality of the entire end
disks gives equality of the two normal columns by FramedRun.joint_frames. -/
def trans (A : AxialRun R P i j) (B : AxialRun R Q j k) :
    AxialRun R (fun v => (P v).trans (Q v)) i k where
  run := A.run.trans B.run (A.exit.trans B.entry.symm)
  entry := by
    change BishopFrame.joinAt A.run.length A.run.frame.tangent B.run.frame.tangent 0 = _
    rw [BishopFrame.joinAt,ite_eq_left A.run.pos]
    exact A.entry
  exit := by
    change BishopFrame.joinAt A.run.length A.run.frame.tangent B.run.frame.tangent (A.run.length+B.run.length) = _
    rw [BishopFrame.joinAt,ite_eq_right (not_lt.mpr (le_add_of_nonneg_right B.run.pos.le)),add_sub_cancel_left]
    exact B.exit
end AxialRun

def bendWorld {A B : Port} (e : Bend A B) (v : Space 2) :
    Path (xyz (e.station,A v)) (xyz (e.station,B v)) := (e.run v).map continuous_xyz

/-- A U-turn (and its time reversal) starts in the outward direction and ends
in the opposite direction. For the reverse, these are the negated forward
terminal and initial tangents, respectively. -/
structure BendFrames (R : ℝ) {A B : Port} (e : Bend A B) (side : ℝ) where
  forward : AxialRun R (bendWorld e) side (-side)
  reverse : AxialRun R (fun v => (bendWorld e v).symm) side (-side)

end Shortcut.Tube
