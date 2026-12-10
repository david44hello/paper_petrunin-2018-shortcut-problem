/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.AxialRun
public import Shortcut.Tube.FrameBase
public import Shortcut.Tube.TurnCoordinates

/-! # Actual two-directional frames of horizontal rods -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped RealInnerProductSpace unitInterval

/-- Forward and reverse traversal of a complete sweep begin and end in the
positive and negative longitudinal directions, respectively. -/
structure SweepFrames {a b : Space 2 → Space 3} (R : ℝ) (P : ∀ v, Path (a v) (b v)) where
  forward : AxialRun R P 1 1
  reverse : AxialRun R (fun v => (P v).symm) (-1) (-1)

def straightNormal {P : Port} (hp : Isometry P) : Space 2 →L[ℝ] Space 3 :=
  baseNormal.comp (linearPart hp).toContinuousLinearEquiv.toContinuousLinearMap

private lemma straightNormal_apply {P : Port} (hp : Isometry P) (v : Space 2) :
    straightNormal hp v = !₂[0,linearPart hp v 0,linearPart hp v 1] := baseNormal_apply _

/-- The linear part of the actual port puts its two normal columns in the
horizontal track's cross-section. The sign is the longitudinal orientation. -/
def straightRodFrame (P : Port) (hp : Isometry P) (L R x sign : ℝ) (hR : 0 < R)
    (hsg : sign^2=1) : BishopFrame L R where
  center := fun s => xyz (x,P 0) + s • axial sign
  tangent := fun _ => axial sign
  normal := fun _ => straightNormal hp
  curvature := fun _ => 0
  center_deriv := fun s _ => by
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id s).smul_const (axial sign)).const_add (xyz (x,P 0)))
  tangent_cont := continuousOn_const
  normal_cont := continuousOn_const
  unit _ _ := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [axial,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,hsg]
  isometry _ _ v := by
    have hn (w : Space 2) : ‖baseNormal w‖ = ‖w‖ := by
      simp [baseNormal_apply,EuclideanSpace.norm_eq,Fin.sum_univ_succ]
    exact (hn (linearPart hp v)).trans ((linearPart hp).norm_map v)
  orthogonal _ _ v := by simp [axial,straightNormal_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  spans_normal _ _ w hw := by
    have hn : sign ≠ 0 := by rintro rfl; norm_num at hsg
    have h0 : w 0 = 0 := by simpa [axial,PiLp.inner_apply,Fin.sum_univ_succ,hn] using hw
    use (linearPart hp).symm (!₂[w 1,w 2] : Space 2)
    rw [straightNormal_apply,LinearIsometryEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [h0]
  tangent_right := fun t _ => by simpa using (hasDerivWithinAt_const t (Ici t) (axial sign))
  normal_right := fun t _ => by simpa using (hasDerivWithinAt_const t (Ici t) (straightNormal hp))
  curvature_bound := fun _ _ => by simp; positivity

theorem straightRodFrame_tubeMap (P : Port) (hp : Isometry P) (L R x sign : ℝ) (hR : 0 < R)
    (hsg : sign^2=1) (s : ℝ) (v : Space 2) :
    (straightRodFrame P hp L R x sign hR hsg).tubeMap s v = xyz (x+s*sign,P v) := by
  change xyz (x,P 0) + s • axial sign + straightNormal hp v = _
  rw [straightNormal_apply]
  have hv := linearPart_add_origin hp v
  ext i
  fin_cases i
  · simp [xyz,axial]
  · simpa [xyz,axial,add_comm] using congrArg (fun z : Space 2 => z 0) hv
  · simpa [xyz,axial,add_comm] using congrArg (fun z : Space 2 => z 1) hv

def straightClock (d : ℝ) : Path (0:ℝ) d where
  toFun t := (t:ℝ)*d
  continuous_toFun := continuous_subtype_val.mul continuous_const
  source' := by simp
  target' := by simp

def rodWorld (P : Port) (x y : ℝ) (v : Space 2) : Path (xyz (x,P v)) (xyz (y,P v)) :=
  ((Rod.line P).run x y v).map continuous_xyz

private theorem rodWorld_apply (P : Port) (x y : ℝ) (v : Space 2) (t : I) :
    rodWorld P x y v t = xyz ((1-(t:ℝ))*x+(t:ℝ)*y,P v) := by
  simp only [rodWorld,Rod.run,Path.map_coe, Function.comp_apply,Path.segment_apply,AffineMap.lineMap_apply_module]
  apply congrArg xyz
  apply Prod.ext
  · rfl
  · change (1-(t:ℝ)) • P v + (t:ℝ) • P v = _
    rw [← add_smul,sub_add_cancel,one_smul]

def directedRod (P : Port) (hp : Isometry P) (R x y sign d : ℝ)
    (hR : 0<R) (hd : 0<d) (hsg : sign^2=1) (hxy : d*sign=y-x) :
    AxialRun R (rodWorld P x y) sign sign where
  run := {
    length := d
    pos := hd
    frame := straightRodFrame P hp d R x sign hR hsg
    clock := straightClock d
    strict := fun _ _ ht => mul_lt_mul_of_pos_right (show (_:ℝ) < _ from ht) hd
    realizes := fun v t => by
      rw [rodWorld_apply,straightRodFrame_tubeMap]
      change xyz ((1-(t:ℝ))*x+(t:ℝ)*y,P v) = xyz (x+((t:ℝ)*d)*sign,P v)
      rw [mul_assoc,hxy]
      ring_nf }
  entry := rfl
  exit := rfl

/-- A left-to-right rod has two certificates even when its port reverses one
or both transverse axes. The backwards arclength clock increases from zero. -/
def rodSweepFrames (P : Port) (hp : Isometry P) (R x y : ℝ) (hR : 0 < R) (hxy : x < y) :
    SweepFrames R (rodWorld P x y) where
  forward := directedRod P hp R x y 1 (y-x) hR (sub_pos.mpr hxy) (by norm_num) (by ring)
  reverse := by
    have h (v : Space 2) : (rodWorld P x y v).symm = rodWorld P y x v := by
      simp only [rodWorld,Path.map_symm,Rod.run,Path.segment_symm]
    simp only [h]
    exact directedRod P hp R y x (-1) (y-x) hR (sub_pos.mpr hxy) (by norm_num) (by ring)

end Shortcut.Tube
