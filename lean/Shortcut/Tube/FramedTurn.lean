/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.FrameArc
public import Shortcut.Tube.FrameJoin
public import Shortcut.Tube.FrameMotion

/-! # An arc-length frame through the two rounded corners and their plateau -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped RealInnerProductSpace

/-- Continue from a framed point on a straight line with its existing tangent
and transverse axes. The length and tube radius can be prescribed independently. -/
def BishopFrame.straightFrom {L R : ℝ} (F : BishopFrame L R) (s : ℝ) (hs : s ∈ Icc 0 L)
    (d W : ℝ) (hW : 0 < W) : BishopFrame d W where
  center := fun u => F.center s + u • F.tangent s
  tangent := fun _ => F.tangent s
  normal := fun _ => F.normal s
  curvature := fun _ => 0
  center_deriv := fun u _ => by simpa only [id_eq,one_smul] using
    (((hasDerivAt_id u).smul_const (F.tangent s)).const_add (F.center s))
  tangent_cont := continuousOn_const
  normal_cont := continuousOn_const
  unit := fun _ _ => F.unit s hs
  isometry := fun _ _ => F.isometry s hs
  orthogonal := fun _ _ => F.orthogonal s hs
  spans_normal := fun _ _ => F.spans_normal s hs
  tangent_right := fun x _ => by simpa using (hasDerivWithinAt_const x (Ici x) (F.tangent s))
  normal_right := fun x _ => by simpa using (hasDerivWithinAt_const x (Ici x) (F.normal s))
  curvature_bound := fun _ _ => by simp; positivity

/-- A thinner tube on the same curve retains the curvature bound. -/
def BishopFrame.thinner {L R : ℝ} (F : BishopFrame L R) {W : ℝ} (hW : 0 < W) (hw : W ≤ R) :
    BishopFrame L W where
  __ := F
  curvature_bound := fun s hs => (F.curvature_bound s hs).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hw (by norm_num)))

namespace RoundedTurn
open Circle

/-- Counterclockwise quarter rotation in the plane of the bend. -/
def rotateQuarter : Space 3 ≃ₗᵢ[ℝ] Space 3 where
  toFun x := !₂[-x 1,x 0,x 2]
  invFun x := !₂[x 1,-x 0,x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply,add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    ring

def cornerLength (R : ℝ) := (4*R)*(Real.pi/2)

def incomingFrame (R : ℝ) (hR : 0 < R) : BishopFrame (cornerLength R) R := quarterFrame (4*R) R (by positivity) hR le_rfl

def turnPlateau (R D : ℝ) (hR : 0 < R) : BishopFrame (D-8*R) R := (incomingFrame R hR).straightFrom (cornerLength R)
  (right_mem_Icc.mpr (by unfold cornerLength; positivity)) (D-8*R) R hR

def returnFrame (R D : ℝ) (hR : 0 < R) : BishopFrame (cornerLength R) R :=
  (incomingFrame R hR).place (!₂[4*R,D-4*R,0]) rotateQuarter (LinearIsometryEquiv.refl ℝ (Space 2))

/-- The arclength curve starts in the positive longitudinal direction, traverses
a quarter-circle, the middle straight segment, and the returning quarter-circle. -/
def framedTurn (R D : ℝ) (hR : 0 < R) (hD : 8*R < D) :
    BishopFrame ((cornerLength R + (D-8*R)) + cornerLength R) R := by
  let A := incomingFrame R hR
  let P := turnPlateau R D hR
  let B := returnFrame R D hR
  have hL : 0 ≤ cornerLength R := by unfold cornerLength; positivity
  have hmid : 0 < D-8*R := by linarith
  have eqθ : cornerLength R / (4*R) = Real.pi/2 := by unfold cornerLength; field_simp
  let AP := A.join P hL hmid.le (by simp [P,turnPlateau,BishopFrame.straightFrom,A])
    rfl rfl
  apply AP.join B (add_nonneg hL hmid.le) hL
  · change BishopFrame.joinAt (cornerLength R) A.center P.center _ = B.center 0
    rw [BishopFrame.joinAt,ite_eq_right (by linarith : ¬ cornerLength R + (D-8*R) < cornerLength R)]
    ext i
    fin_cases i <;> simp [P,B,incomingFrame,turnPlateau,returnFrame,BishopFrame.straightFrom,
      quarterFrame,firstArc,T,BishopFrame.place,rotateQuarter,eqθ]
    ring
  · change BishopFrame.joinAt (cornerLength R) A.tangent P.tangent _ = B.tangent 0
    rw [BishopFrame.joinAt,ite_eq_right (by linarith : ¬ cornerLength R + (D-8*R) < cornerLength R)]
    ext i
    fin_cases i <;> simp [P,B,incomingFrame,turnPlateau,returnFrame,BishopFrame.straightFrom,
      quarterFrame,T,BishopFrame.place,rotateQuarter,eqθ]
  · change BishopFrame.joinAt (cornerLength R) A.normal P.normal _ = B.normal 0
    rw [BishopFrame.joinAt,ite_eq_right (by linarith : ¬ cornerLength R + (D-8*R) < cornerLength R)]
    ext v i
    fin_cases i <;> simp [P,B,incomingFrame,turnPlateau,returnFrame,BishopFrame.straightFrom,
      quarterFrame,BishopFrame.place,BishopFrame.moveNormal_apply,columns_apply,rotateQuarter,eqθ]

end RoundedTurn
end Shortcut
