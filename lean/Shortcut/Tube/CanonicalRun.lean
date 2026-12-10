/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.FramedRun
public import Shortcut.Tube.FramedTurn

/-! # Normal sections of a rounded turn with its actual concatenation clock -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.Canonical
open Set
open scoped unitInterval

def enter (r : ℝ) (v : Space 2) :
    Path (!₂[0,v 0,v 1] : Space 3) !₂[r-v 0,r,v 1] where
  toFun t := !₂[(r-v 0)*Real.sin ((t:ℝ)*(Real.pi/2)),r-(r-v 0)*Real.cos ((t:ℝ)*(Real.pi/2)),v 1]
  continuous_toFun := by apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop
  source' := by simp
  target' := by simp

def middle (r D : ℝ) (v : Space 2) :
    Path (!₂[r-v 0,r,v 1] : Space 3) !₂[r-v 0,D-r,v 1] :=
  Path.segment _ _

def leave (r D : ℝ) (v : Space 2) :
    Path (!₂[0,D-v 0,v 1] : Space 3) !₂[r-v 0,D-r,v 1] where
  toFun t := !₂[(r-v 0)*Real.sin ((t:ℝ)*(Real.pi/2)),D-r+(r-v 0)*Real.cos ((t:ℝ)*(Real.pi/2)),v 1]
  continuous_toFun := by apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop
  source' := by simp
  target' := by simp

/-- A linear clock on an elementary piece with the specified arclength. -/
def clock (L : ℝ) : Path (0:ℝ) L where
  toFun t := (t:ℝ)*L
  continuous_toFun := continuous_subtype_val.mul continuous_const
  source' := by simp
  target' := by simp

theorem clock_strict {L : ℝ} (h : 0 < L) : StrictMono (clock L) :=
  fun _ _ ht => mul_lt_mul_of_pos_right (show (_:ℝ)<_ from ht) h

variable {r R D : ℝ}

def front (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) : FramedRun R (enter r) where
  length := r*(Real.pi/2)
  pos := mul_pos hr Real.pi_div_two_pos
  clock := clock _
  strict := clock_strict (mul_pos hr Real.pi_div_two_pos)
  frame := RoundedTurn.Circle.quarterFrame r R hr hR room
  realizes v t := by
    have θ : ((t:ℝ)*(r*(Real.pi/2)))/r = t*(Real.pi/2) := by field_simp
    ext i
    fin_cases i <;> simp [enter,clock,BishopFrame.tubeMap,RoundedTurn.Circle.quarterFrame,
      RoundedTurn.firstArc,RoundedTurn.Circle.columns_apply,θ] <;> ring

def plateau (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) :
    FramedRun R (middle r D) where
  length := D-2*r
  pos := sub_pos.mpr hD
  clock := clock _
  strict := clock_strict (sub_pos.mpr hD)
  frame := (RoundedTurn.Circle.quarterFrame r R hr hR room).straightFrom (r*(Real.pi/2))
    (right_mem_Icc.mpr (mul_pos hr Real.pi_div_two_pos).le) _ R hR
  realizes v t := by
    have θ : r*(Real.pi/2)/r = Real.pi/2 := by field_simp
    ext i
    fin_cases i <;> simp [middle,Path.segment_apply,AffineMap.lineMap_apply_module,clock,BishopFrame.tubeMap,
      BishopFrame.straightFrom,RoundedTurn.Circle.quarterFrame,RoundedTurn.firstArc,
      RoundedTurn.Circle.columns_apply,RoundedTurn.Circle.T,θ] <;> ring

def back (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (D : ℝ) :
    FramedRun R (fun v => (leave r D v).symm) where
  length := r*(Real.pi/2)
  pos := mul_pos hr Real.pi_div_two_pos
  clock := clock _
  strict := clock_strict (mul_pos hr Real.pi_div_two_pos)
  frame := (RoundedTurn.Circle.quarterFrame r R hr hR room).place !₂[r,D-r,0]
    RoundedTurn.rotateQuarter (LinearIsometryEquiv.refl ℝ (Space 2))
  realizes v t := by
    have θ : ((t:ℝ)*(r*(Real.pi/2)))/r = t*(Real.pi/2) := by field_simp
    have θ' : (1-(t:ℝ))*(Real.pi/2) = Real.pi/2-t*(Real.pi/2) := by ring
    rw [BishopFrame.place_tubeMap]
    ext i
    fin_cases i <;> simp [leave,Path.symm_apply,unitInterval.coe_symm_eq,clock,BishopFrame.tubeMap,
      RoundedTurn.Circle.quarterFrame,RoundedTurn.firstArc,RoundedTurn.Circle.columns_apply,
      RoundedTurn.rotateQuarter,θ,θ',Real.sin_sub,Real.cos_sub] <;> ring

theorem front_join (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) :
    (front hr hR room).frame.tangent (front hr hR room).length = (plateau hr hR room hD).frame.tangent 0 := rfl

theorem back_join (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) :
    (plateau hr hR room hD).frame.tangent (plateau hr hR room hD).length =
      (back hr hR room D).frame.tangent 0 := by
  have θ : r*(Real.pi/2)/r = Real.pi/2 := by field_simp
  ext i
  fin_cases i <;> simp [plateau,back,BishopFrame.straightFrom,BishopFrame.place,
    RoundedTurn.Circle.quarterFrame,RoundedTurn.Circle.T,RoundedTurn.rotateQuarter,θ]

def run (r D : ℝ) (v : Space 2) :=
  (((enter r v).trans (middle r D v)).trans (leave r D v).symm)

def runRight (r D : ℝ) (v : Space 2) :=
  (enter r v).trans ((middle r D v).trans (leave r D v).symm)

def framed (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) : FramedRun R (run r D) := by
  let A := front hr hR room
  let B := plateau hr hR room hD
  let C := back hr hR room D
  let AB := A.trans B (front_join hr hR room hD)
  apply AB.trans C
  change BishopFrame.joinAt A.length A.frame.tangent B.frame.tangent (A.length+B.length) = C.frame.tangent 0
  have hn : ¬ A.length+B.length < A.length := by linarith [B.pos]
  simpa only [BishopFrame.joinAt,ite_eq_right hn,add_sub_cancel_left] using back_join hr hR room hD

def framedRight (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) : FramedRun R (runRight r D) := by
  let A := front hr hR room
  let B := plateau hr hR room hD
  let C := back hr hR room D
  let BC := B.trans C (back_join hr hR room hD)
  apply A.trans BC
  change A.frame.tangent A.length = BishopFrame.joinAt B.length B.frame.tangent C.frame.tangent 0
  rw [BishopFrame.joinAt,ite_eq_left B.pos]
  exact front_join hr hR room hD

end Shortcut.Tube.Canonical
