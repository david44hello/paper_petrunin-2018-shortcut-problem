/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Turn
public import Mathlib.Analysis.Convex.PathConnected

/-! # Recovering the time of a rounded turn from an offset point -/

@[expose] public section
noncomputable section
namespace Shortcut.RoundedTurn
open Set
open scoped unitInterval

/-- A transverse clock in normalized turn coordinates. The two arc branches use
polar direction, so changing the radius of a parallel circle does not affect it. -/
def progress (A D x y : ℝ) : ℝ :=
  if y ≤ A then x / Real.sqrt (x^2+(A-y)^2)
  else if y < D-A then 1+(y-A)/(D-2*A)
  else 3-x/Real.sqrt (x^2+(y-(D-A))^2)

private lemma polar_length {r sn cs : ℝ} (hr : 0 < r) (h : sn^2+cs^2=1) :
    Real.sqrt ((r*sn)^2+(r*cs)^2) = r := by
  rw [mul_pow,mul_pow,← mul_add,h,mul_one,Real.sqrt_sq hr.le]

theorem progress_first (A D : ℝ) {r sn cs : ℝ} (hr : 0 < r) (hc : 0 ≤ cs)
    (h : sn^2+cs^2=1) : progress A D (r*sn) (A-r*cs) = sn := by
  rw [progress,ite_eq_left (sub_le_self _ (mul_nonneg hr.le hc)),sub_sub_cancel,
    polar_length hr h]
  field_simp

theorem progress_last {A D r sn cs : ℝ} (hD : 2*A < D) (hr : 0 < r) (hc : 0 ≤ cs)
    (h : sn^2+cs^2=1) : progress A D (r*sn) (D-A+r*cs) = 3-sn := by
  have hrc := mul_nonneg hr.le hc
  rw [progress,ite_eq_right (by linarith),ite_eq_right (by linarith),add_sub_cancel_left,polar_length hr h]
  field_simp

theorem progress_middle {A D r : ℝ} (hD : 2*A < D) (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc 0 1) : progress A D r (A+t*(D-2*A)) = 1+t := by
  rcases ht.1.eq_or_lt with he|hlo
  · subst t; simp [progress,Real.sqrt_sq hr.le,hr.ne']
  rcases ht.2.eq_or_lt with he|hhi
  · subst t
    rw [show A+1*(D-2*A)=D-A by ring]
    simp [progress,not_le.mpr (show A < D-A by linarith),Real.sqrt_sq hr.le,hr.ne']
    norm_num
  have hp : 0 < D-2*A := by linarith
  rw [progress,ite_eq_right (by nlinarith [mul_pos hlo hp]),ite_eq_left (by nlinarith [mul_pos (sub_pos.mpr hhi) hp])]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']

def arcClock : Path (0:ℝ) 1 where
  toFun t := Real.sin ((t:ℝ)*(Real.pi/2))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def backwardClock : Path (3:ℝ) 2 where
  toFun t := 3-arcClock t
  continuous_toFun := continuous_const.sub arcClock.continuous
  source' := by norm_num
  target' := by norm_num

def turnClock := (arcClock.trans (Path.segment (1:ℝ) 2)).trans backwardClock.symm

theorem strictMono_trans {a b c : ℝ} {p : Path a b} {q : Path b c}
    (hp : StrictMono p) (hq : StrictMono q) : StrictMono (p.trans q) := by
  intro u v huv
  have h : (u:ℝ) < v := huv
  simp only [Path.trans_apply]
  split_ifs with hu hv hv
  · exact hp (show 2*(u:ℝ) < 2*(v:ℝ) by linarith)
  · refine (hp.monotone unitInterval.le_one').trans_lt ?_
    refine (p.target.trans q.source.symm).trans_lt (hq ?_)
    change 0 < 2*(v:ℝ)-1
    linarith
  · exfalso; linarith
  · exact hq (show 2*(u:ℝ)-1 < 2*(v:ℝ)-1 by linarith)

private lemma arcClock_strict : StrictMono arcClock := by
  intro u v huv
  have hu := u.2.1
  have hv := v.2.2
  have h : (u:ℝ) < v := huv
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [Real.pi_pos,mul_nonneg hu Real.pi_pos.le])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hv) Real.pi_pos.le])
    (mul_lt_mul_of_pos_right h Real.pi_div_two_pos)

theorem turnClock_strict : StrictMono turnClock := by
  apply strictMono_trans (strictMono_trans arcClock_strict ?_)
  · intro u v huv
    change 3-arcClock (unitInterval.symm u) < 3-arcClock (unitInterval.symm v)
    apply sub_lt_sub_left
    apply arcClock_strict
    change 1-(v:ℝ) < 1-(u:ℝ)
    exact sub_lt_sub_left (show (u:ℝ) < v from huv) _
  · intro u v huv
    simp only [Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]
    linarith [show (u:ℝ) < v from huv]

end Shortcut.RoundedTurn
