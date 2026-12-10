/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.FramedBasis
public import Shortcut.Tube.BendModel

/-! # Actual frames on all inherited and fresh turns -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.BendOrigin
open scoped unitInterval

/-- Both orientations carry the arclength frame of the actual transported
normal sections, with curvature bounded at the child scale. -/
def frames {g : Regime} {k : ℕ} {A Z : Port} {e : Bend A Z} (O : BendOrigin g k e) :
    BendFrames (radius g k) e O.plane.side := by
  let B := O.basis
  let r := 4*radius g (O.step+1)
  let x := O.plane.atLevel (O.step+1)
  let side := O.plane.side
  have hs : side^2=1 := by dsimp [side]; cases O.plane <;> norm_num [TurnPlane.side]
  have room : 4*radius g k ≤ B.rad r := O.room
  have pos : 2*B.rad r < B.span := O.plateau_pos
  refine ⟨B.axialOfModel (plane := x) O.parent O.parent_iso hs (radius_pos ..) room pos (bendWorld e) ?_,
    B.reverse.axialOfRightModel (plane := x) O.parent O.parent_iso hs (radius_pos ..)
      (B.reverse_rad r ▸ room) (by rwa [B.reverse_rad,B.reverse_span])
      (fun v => (bendWorld e v).symm) ?_⟩
  · intro v t
    change xyz (e.run v t) = _
    rw [O.model]
    exact B.forward_model O.parent x side r v t
  · intro v t
    change xyz (e.run v (unitInterval.symm t)) = _
    rw [O.model]
    exact B.reverse_model O.parent x side r v t

end Shortcut.Tube.BendOrigin
