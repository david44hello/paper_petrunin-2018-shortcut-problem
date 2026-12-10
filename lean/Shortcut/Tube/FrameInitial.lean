/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction
public import Shortcut.Tube.FrameBase
public import Shortcut.Tube.FramedRun

/-! # The initial stage is the straight framed tube -/

@[expose] public section
noncomputable section
namespace Shortcut
namespace Tube
open scoped unitInterval

/-- The recursive swept map starts with precisely this framed straight segment. -/
theorem stagePath_zero_eq (g : Regime) (v : Space 2) (t : unitInterval) :
    stagePath g 0 v t = (baseFrame g).tubeMap t v := by
  change xyz ((Path.segment ((0:ℝ),basePort v) (1,basePort v)) t) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, base_tubeMap]
  ext i
  fin_cases i <;> simp [xyz,basePort] <;> ring


/-- The initial recursive family has the identity arclength clock. -/
def stageZeroFramed (g : Regime) : FramedRun (radius g 0) (stagePath g 0) where
  length := 1
  pos := zero_lt_one
  frame := baseFrame g
  clock := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩
  strict := fun _ _ h => h
  realizes := stagePath_zero_eq g

end Tube
end Shortcut
