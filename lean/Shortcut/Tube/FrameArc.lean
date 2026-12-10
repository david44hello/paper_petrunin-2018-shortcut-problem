/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Bishop
public import Shortcut.Tube.Turn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The arc-length Bishop frame of a quarter-circle -/

@[expose] public section
noncomputable section
namespace Shortcut.RoundedTurn
namespace Circle
open Set
open scoped RealInnerProductSpace

def T (s : ℝ) : Space 3 := !₂[Real.cos s,Real.sin s,0]
def N (s : ℝ) : Space 3 := !₂[-Real.sin s,Real.cos s,0]
def Z : Space 3 := !₂[0,0,1]
def proj (i : Fin 2) : Space 2 →L[ℝ] ℝ := PiLp.proj 2 _ i
def columns (s : ℝ) : Space 2 →L[ℝ] Space 3 :=
  (proj 0).smulRight (N s) + (proj 1).smulRight Z

theorem derivative_vec {a b c : ℝ → ℝ} {a' b' c' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun s => (!₂[a s,b s,c s] : Space 3)) (!₂[a',b',c'] : Space 3) x := by
  have h : HasDerivAt (fun s => (![a s,b s,c s] : Fin 3 → ℝ)) ![a',b',c'] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem derivT (s : ℝ) : HasDerivAt T (N s) s :=
  derivative_vec (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const ..)

theorem derivN (s : ℝ) : HasDerivAt N (-(T s)) s := by
  have h := derivative_vec (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)
    (hasDerivAt_const s (0:ℝ))
  apply h.congr_deriv
  ext i
  fin_cases i <;> simp [T]

theorem columns_apply (s : ℝ) (v : Space 2) :
    columns s v = !₂[-(v 0)*Real.sin s,v 0*Real.cos s,v 1] := by
  ext i
  fin_cases i <;> simp [columns,proj,N,Z]

theorem unitT (s : ℝ) : ‖T s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [T,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,add_comm]

theorem columns_isometry (s : ℝ) (v : Space 2) : ‖columns s v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [columns_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp
  nlinarith only [congrArg ((v 0)^2 * ·) (Real.sin_sq_add_cos_sq s)]

theorem columns_orthogonal (s : ℝ) (v : Space 2) : ⟪T s,columns s v⟫ = 0 := by
  simp [T,columns_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem columns_span (s : ℝ) (x : Space 3) (hx : ⟪x,T s⟫ = 0) :
    ∃ v, columns s v = x := by
  refine ⟨!₂[-x 0*Real.sin s + x 1*Real.cos s,x 2],?_⟩
  have hxy : Real.cos s * x 0 + Real.sin s * x 1 = 0 := by
    simpa [T,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm] using hx
  rw [columns_apply]
  ext i
  fin_cases i <;> simp
  · nlinarith only [congrArg (· * Real.cos s) hxy,congrArg (x 0 * ·) (Real.sin_sq_add_cos_sq s)]
  · nlinarith only [congrArg (· * Real.sin s) hxy,congrArg (x 1 * ·) (Real.sin_sq_add_cos_sq s)]

theorem deriv_columns (s : ℝ) :
    HasDerivAt columns ((proj 0).smulRight (-(T s))) s := by
  exact (((ContinuousLinearMap.smulRightL ℝ (Space 2) (Space 3) (proj 0)).hasFDerivAt.comp_hasDerivAt
    s (derivN s)).add_const ((proj 1).smulRight Z))

/-- Canonical incoming quarter-circle of radius r at tube radius R. The
same frame works for larger inherited circle radii after taking offsets. -/
def quarterFrame (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (room : 4*R ≤ r) :
    BishopFrame (r*(Real.pi/2)) R where
  center := fun s => firstArc (r/4) (s/r)
  tangent := fun s => T (s/r)
  normal := fun s => columns (s/r)
  curvature := fun _ => !₂[1/r,0]
  center_deriv := by
    intro s _
    have ha := ((arc_derivatives (r/4) 0 (s/r)).1).scomp s ((hasDerivAt_id s).div_const r)
    simp only [Function.comp_def,id_eq] at ha
    apply ha.congr_deriv
    ext i
    fin_cases i <;> simp [T] <;> field_simp
  tangent_cont := ((continuous_iff_continuousAt.mpr fun s => (derivT s).continuousAt).comp
    (continuous_id.div_const r)).continuousOn
  normal_cont := ((continuous_iff_continuousAt.mpr fun s => (deriv_columns s).continuousAt).comp
    (continuous_id.div_const r)).continuousOn
  unit := fun s _ => unitT _
  isometry := fun s _ => columns_isometry _
  orthogonal := fun s _ => columns_orthogonal _
  spans_normal := fun s _ => columns_span _
  tangent_right := by
    intro s _
    have ht := ((derivT (s/r)).scomp s ((hasDerivAt_id s).div_const r)).hasDerivWithinAt (s := Ici s)
    simp only [Function.comp_def,id_eq] at ht
    apply ht.congr_deriv
    ext i
    fin_cases i <;> simp [columns_apply,N]
  normal_right := by
    intro s _
    have hn := ((deriv_columns (s/r)).scomp s ((hasDerivAt_id s).div_const r)).hasDerivWithinAt (s := Ici s)
    simp only [Function.comp_def,id_eq] at hn
    apply hn.congr_deriv
    ext v i
    simp [proj,innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  curvature_bound := by
    intro s _
    have he : ‖(!₂[1/r,0] : Space 2)‖ = 1/r := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) room

end Circle
end Shortcut.RoundedTurn
