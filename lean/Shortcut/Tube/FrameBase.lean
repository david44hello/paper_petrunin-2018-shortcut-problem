/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Parameters
public import Shortcut.Tube.Metric

/-! # Regularity of Bishop curves and the straight initial tube -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped RealInnerProductSpace unitInterval

/-- The one-sided curvature bounds across the joins give the global Lipschitz
constant of the unit tangent. Together with the center derivative this is C¹,¹. -/
theorem BishopFrame.tangent_lipschitz {L R : ℝ} (F : BishopFrame L R) (hR : 0 < R) :
    LipschitzOnWith ⟨1/(4*R),by positivity⟩ F.tangent (Icc 0 L) := by
  have bound {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
      ‖F.tangent y - F.tangent x‖ ≤ 1/(4*R)*(y-x) := by
    have sub : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx.1 hy.2
    have sub' {s} (hs : s ∈ Ico x y) : s ∈ Ico 0 L := ⟨hx.1.trans hs.1,hs.2.trans_le hy.2⟩
    apply norm_image_sub_le_of_norm_deriv_right_le_segment (F.tangent_cont.mono sub)
      (fun s hs => F.tangent_right s (sub' hs)) _ _ (right_mem_Icc.mpr hxy)
    intro s hs
    rw [F.isometry s (sub ⟨hs.1,hs.2.le⟩)]
    exact F.curvature_bound s (sub' hs)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  change dist (F.tangent x) (F.tangent y) ≤ (1/(4*R))*dist x y
  rcases le_total y x with h|h
  · simpa only [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using bound hy hx h
  · rw [dist_comm (F.tangent x),dist_comm x]
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using bound hx hy h

namespace Tube

def baseNormal : Space 2 →L[ℝ] Space 3 :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (!₂[0,1,0] : Space 3) +
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (!₂[0,0,1] : Space 3)

theorem baseNormal_apply (v : Space 2) : baseNormal v = !₂[0,v 0,v 1] := by
  ext i
  fin_cases i <;> simp [baseNormal]

def baseCenter (s : ℝ) : Space 3 := s • (!₂[1,0,0] : Space 3) + !₂[0,1/2,1/2]

theorem baseCenter_apply (s : ℝ) : baseCenter s = !₂[s,1/2,1/2] := by
  ext i
  fin_cases i <;> simp [baseCenter]

/-- Actual zero-curvature parallel frame of the initial axial segment. -/
def baseFrame (g : Regime) : BishopFrame 1 (radius g 0) where
  center := baseCenter
  tangent := fun _ => !₂[1,0,0]
  normal := fun _ => baseNormal
  curvature := fun _ => 0
  center_deriv := fun s _ => by
    unfold baseCenter
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id s).smul_const (!₂[1,0,0] : Space 3)).add_const (!₂[0,1/2,1/2] : Space 3))
  tangent_cont := continuousOn_const
  normal_cont := continuousOn_const
  unit := fun _ _ => by simp [EuclideanSpace.norm_eq,Fin.sum_univ_succ]
  isometry := fun _ _ v => by
    rw [baseNormal_apply]
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_succ]
  orthogonal := fun _ _ v => by simp [baseNormal_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  spans_normal := by
    intro s hs x h
    have h0 : x 0 = 0 := by simpa [PiLp.inner_apply,Fin.sum_univ_succ] using h
    refine ⟨!₂[x 1,x 2],?_⟩
    rw [baseNormal_apply]
    ext i
    fin_cases i <;> simp [h0]
  tangent_right := fun s _ => by simpa using (hasDerivWithinAt_const s (Ici s) (!₂[1,0,0] : Space 3))
  normal_right := fun s _ => by simpa using (hasDerivWithinAt_const s (Ici s) baseNormal)
  curvature_bound := fun _ _ => by norm_num [radius]

theorem base_tubeMap (g : Regime) (s : ℝ) (v : Space 2) :
    (baseFrame g).tubeMap s v = !₂[s,1/2+v 0,1/2+v 1] := by
  rw [BishopFrame.tubeMap]
  change baseCenter s + baseNormal v = _
  rw [baseCenter_apply,baseNormal_apply]
  ext i
  fin_cases i <;> simp

theorem baseFrame_injective (g : Regime) :
    Function.Injective (fun z : ℝ × Space 2 => (baseFrame g).tubeMap z.1 z.2) := by
  rintro ⟨t,v⟩ ⟨s,w⟩ h
  simp only [base_tubeMap] at h
  apply Prod.ext
  · simpa using congrArg (fun z : Space 3 => z 0) h
  · ext i
    fin_cases i
    · simpa using congrArg (fun z : Space 3 => z 1) h
    · simpa using congrArg (fun z : Space 3 => z 2) h

end Tube
end Shortcut
