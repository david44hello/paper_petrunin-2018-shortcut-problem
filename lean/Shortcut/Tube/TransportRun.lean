/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.CanonicalRun
public import Shortcut.Tube.BendBasis

/-! # Rigid transport of a path family with its arclength clock -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

namespace FramedRun
variable {a b c d : Space 2 → Space 3} {P : ∀ v, Path (a v) (b v)} {Q : ∀ v, Path (c v) (d v)}
variable {R : ℝ}

/-- Normal offsets may be reoriented independently of the rigid world placement. -/
def transport (F : FramedRun R P) (W : Space 3 → Space 3) (hW : Isometry W)
    (V : Space 2 ≃ₗᵢ[ℝ] Space 2) (eqn : ∀ v t, Q v t = W (P (V v) t)) : FramedRun R Q where
  length := F.length
  pos := F.pos
  clock := F.clock
  strict := F.strict
  frame := F.frame.place (W 0) (linearPart hW) V
  realizes v t := by
    rw [eqn,F.realizes,BishopFrame.place_tubeMap,add_comm,linearPart_add_origin]

theorem trans_tangent_start {q : ∀ v, Path (b v) (c v)} (F : FramedRun R P) (G : FramedRun R q)
    (h : F.frame.tangent F.length=G.frame.tangent 0) :
    (F.trans G h).frame.tangent 0 = F.frame.tangent 0 := by
  exact ite_eq_left F.pos

theorem trans_tangent_end {q : ∀ v, Path (b v) (c v)} (F : FramedRun R P) (G : FramedRun R q)
    (h : F.frame.tangent F.length=G.frame.tangent 0) :
    (F.trans G h).frame.tangent (F.trans G h).length = G.frame.tangent G.length := by
  change BishopFrame.joinAt F.length F.frame.tangent G.frame.tangent (F.length+G.length) = _
  rw [BishopFrame.joinAt,ite_eq_right (by linarith [G.pos]),add_sub_cancel_left]

end FramedRun

namespace Canonical
variable {r R D : ℝ}

theorem framed_ends (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) :
    (framed hr hR room hD).frame.tangent 0 = !₂[1,0,0] ∧
      (framed hr hR room hD).frame.tangent (framed hr hR room hD).length = !₂[-1,0,0] := by
  have θ : r*(Real.pi/2)/r = Real.pi/2 := by field_simp
  constructor
  · simp only [framed,FramedRun.trans_tangent_start]
    simp [front,RoundedTurn.Circle.quarterFrame,RoundedTurn.Circle.T]
  · simp only [framed,FramedRun.trans_tangent_end]
    ext i
    fin_cases i <;> simp [back,BishopFrame.place,RoundedTurn.Circle.quarterFrame,RoundedTurn.Circle.T,
      RoundedTurn.rotateQuarter,θ]

theorem framedRight_ends (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) (hD : 2*r < D) :
    (framedRight hr hR room hD).frame.tangent 0 = !₂[1,0,0] ∧
      (framedRight hr hR room hD).frame.tangent (framedRight hr hR room hD).length = !₂[-1,0,0] := by
  have θ : r*(Real.pi/2)/r = Real.pi/2 := by field_simp
  constructor
  · simp only [framedRight,FramedRun.trans_tangent_start]
    simp [front,RoundedTurn.Circle.quarterFrame,RoundedTurn.Circle.T]
  · simp only [framedRight,FramedRun.trans_tangent_end]
    ext i
    fin_cases i <;> simp [back,BishopFrame.place,RoundedTurn.Circle.quarterFrame,RoundedTurn.Circle.T,
      RoundedTurn.rotateQuarter,θ]

end Canonical

theorem world_heading (P : Port) (hP : Isometry P) (x side : ℝ) (hs : side^2=1)
    (p : Space 2) (U : Space 2 ≃ₗᵢ[ℝ] Space 2) (o : Space 2) (d : ℝ) :
    linearPart (world_isometry P hP x side hs p U o) !₂[d,0,0] = !₂[side*d,0,0] := by
  have h := linearPart_add_origin (world_isometry P hP x side hs p U o) (!₂[d,0,0] : Space 3)
  have h' : linearPart (world_isometry P hP x side hs p U o) !₂[d,0,0] =
      world P x side p U o !₂[d,0,0] - world P x side p U o 0 := eq_sub_of_add_eq h
  rw [h']
  ext i
  fin_cases i <;> simp [world,firstTwo,xyz]

end Shortcut.Tube
