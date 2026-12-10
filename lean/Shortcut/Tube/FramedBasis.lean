/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.TransportRun
public import Shortcut.Tube.AxialRun
public import Shortcut.Tube.BendOrigins

/-! # Framing a transported turn at the actual child radius -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

namespace BendOrigin
variable {g : Regime} {k : ℕ} {A Z : Port} {e : Bend A Z}

def basis (O : BendOrigin g k e) : BendBasis where
  p := O.startSite
  q := O.endSite
  f := O.signs
  g := flip O.signs O.axis
  off := O.offset
  off_iso := O.offset_iso
  distinct := by
    intro eq
    have h := O.spacing
    rw [eq,sub_self,norm_zero] at h
    linarith [radius_pos g (O.step+1)]
  reflect := by
    let d := ‖O.endSite-O.startSite‖⁻¹ • (O.endSite-O.startSite)
    have hn : O.endSite-O.startSite ≠ 0 := by
      intro eq
      have h := O.spacing
      rw [eq,norm_zero] at h
      linarith [radius_pos g (O.step+1)]
    apply reflect_axis O.signs O.axis d (by simp [d,norm_smul,hn])
    intro j hj
    simp [d,PiLp.sub_apply,O.straight j hj]

theorem room (O : BendOrigin g k e) :
    4*radius g k ≤ O.basis.rad (4*radius g (O.step+1)) := by
  have mono : Antitone (radius g) := antitone_nat_of_succ_le (fun i => by
    linarith [radius_contract g i,radius_pos g (i+1)])
  exact O.basis.radius_room (radius_pos ..).le (mono O.le_stage) O.fits

theorem plateau_pos (O : BendOrigin g k e) :
    2*O.basis.rad (4*radius g (O.step+1)) < O.basis.span := by
  apply O.basis.span_room
  change 2*(4*radius g (O.step+1)) < ‖O.endSite-O.startSite‖
  linarith only [O.spacing]

end BendOrigin

namespace BendBasis
variable {R r plane side : ℝ} {a b : Space 2 → Space 3} (B : BendBasis)
variable (P : Port) (hP : Isometry P) (hs : side^2=1) (hR : 0 < R)
  (room : 4*R ≤ B.rad r) (middle : 2*B.rad r < B.span)
  (Q : ∀ v, Path (a v) (b v))

def axialOfModel
    (h : ∀ v t, Q v t = B.W P plane side r (Canonical.run (B.rad r) B.span (B.V v) t)) :
    AxialRun R Q side (-side) := by
  have hr : 0 < B.rad r := by linarith
  let F := Canonical.framed hr hR room middle
  let W := B.W P plane side r
  let hW := B.W_iso P hP plane side r hs
  have wh (d : ℝ) : linearPart hW !₂[d,0,0] = !₂[side*d,0,0] :=
    world_heading P hP (plane-side*r) side hs B.p B.U B.o d
  let F' := F.transport W hW B.V h
  have ends := Canonical.framed_ends hr hR room middle
  refine ⟨F',?_,?_⟩
  · change linearPart hW (F.frame.tangent 0) = _
    rw [show F.frame.tangent 0 = _ from ends.1,wh]
    simp [axial]
  · change linearPart hW (F.frame.tangent F.length) = _
    rw [show F.frame.tangent F.length = _ from ends.2,wh]
    simp [axial]

def axialOfRightModel
    (h : ∀ v t, Q v t = B.W P plane side r (Canonical.runRight (B.rad r) B.span (B.V v) t)) :
    AxialRun R Q side (-side) := by
  have hr : 0 < B.rad r := by linarith
  let F := Canonical.framedRight hr hR room middle
  let W := B.W P plane side r
  let hW := B.W_iso P hP plane side r hs
  have wh (d : ℝ) : linearPart hW !₂[d,0,0] = !₂[side*d,0,0] :=
    world_heading P hP (plane-side*r) side hs B.p B.U B.o d
  let F' := F.transport W hW B.V h
  have ends := Canonical.framedRight_ends hr hR room middle
  refine ⟨F',?_,?_⟩
  · change linearPart hW (F.frame.tangent 0) = _
    rw [show F.frame.tangent 0 = _ from ends.1,wh]
    simp [axial]
  · change linearPart hW (F.frame.tangent F.length) = _
    rw [show F.frame.tangent F.length = _ from ends.2,wh]
    simp [axial]

end BendBasis
end Shortcut.Tube
