/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Variable contraction schedule of Corollary 1.1 -/

@[expose] public section
noncomputable section
namespace Shortcut
open Filter Real
open scoped Topology

/-- The logarithm of the reciprocal stage radius. -/
def logInvScale (k : ℕ) : ℝ :=
  log 10000 + k * log 100000 + log 2 / 2 * k * (k + 1)

def stageScale (k : ℕ) : ℝ := exp (-logInvScale k)
def stageMultiplicity (k : ℕ) : ℕ := 600000 * 2 ^ k

theorem stageScale_zero : stageScale 0 = 1 / 10000 := by
  simp [stageScale, logInvScale, exp_neg, exp_log, one_div]

theorem logInvScale_succ (k : ℕ) : logInvScale (k+1) =
    logInvScale k + log 100000 + (k+1) * log 2 := by
  unfold logInvScale
  push_cast
  ring

theorem stageScale_succ (k : ℕ) : stageScale (k+1) =
    stageScale k / (100000 * (2 : ℝ) ^ (k+1)) := by
  rw [stageScale, logInvScale_succ, neg_add, neg_add, exp_add, exp_add, exp_neg (log _),
    exp_neg, add_comm (k : ℝ) 1]
  have h : exp ((1 + (k : ℝ)) * log 2) = (2 : ℝ) ^ (k+1) := by
    rw [add_mul, exp_add, one_mul, exp_log (by norm_num : (0:ℝ)<2), exp_nat_mul,
      exp_log (by norm_num : (0:ℝ)<2)]
    ring
  rw [exp_neg, h, exp_log (by norm_num : (0 : ℝ)<100000)]
  simp [stageScale, exp_neg, div_eq_mul_inv, mul_assoc, mul_comm]

theorem stageScale_pos (k : ℕ) : 0 < stageScale k := exp_pos _

theorem logInvScale_nonneg (k : ℕ) : 0 ≤ logInvScale k := by
  unfold logInvScale
  positivity

theorem stageScale_le_one (k : ℕ) : stageScale k ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (logInvScale_nonneg k))

theorem stageScale_antitone : Antitone stageScale := by
  apply antitone_nat_of_succ_le
  intro k
  rw [stageScale_succ]
  apply div_le_self (stageScale_pos _).le
  have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k+1)
  linarith

theorem stageScale_tendsto : Tendsto stageScale atTop (𝓝 0) := by
  apply tendsto_exp_neg_atTop_nhds_zero.comp
  apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) * log 100000)
  · intro k
    unfold logInvScale
    have : 0 ≤ log 2 / 2 * (k : ℝ) * (k+1) := by positivity
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 10000)]
  · exact tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num))

theorem scaled_length_bound {L : ℕ → ℝ} (h0 : L 0 ≤ 1)
    (hL : ∀ k, L (k+1) ≤ 10 * stageMultiplicity (k+1) * L k) (k : ℕ) :
    L k * stageScale k ≤ (60 : ℝ)^k := by
  induction k with
  | zero => rw [stageScale_zero, pow_zero]; linarith
  | succ k ih =>
    have hs := mul_le_mul_of_nonneg_right (hL k) (stageScale_pos (k+1)).le
    refine hs.trans ?_
    rw [stageScale_succ, pow_succ (60 : ℝ)]
    simp only [stageMultiplicity, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : (2:ℝ)^(k+1) ≠ 0 := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (2:ℝ)^(k+1))]

private theorem eventually_linear_le_quadratic (a b c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, a*k+b ≤ c*(k:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((|a|+|b|)/c)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with k hk hk1
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h := (div_le_iff₀ hc).mp (hN.trans hk')
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right (le_abs_self a) (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hk1' (abs_nonneg b), le_abs_self b]

/-- The next finer cover pays both the missing scale ratio and the factor
60 per stage. The quadratic term absorbs both losses for every excess exponent. -/
theorem eventually_next_log_bound {e : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, log 2 + ((k:ℝ)+1)*log 60 + 2*logInvScale (k+1) ≤
      (2+e)*(logInvScale k - log 2) := by
  have h := eventually_linear_le_quadratic
    (log 60 + 2*log 2 - e*(log 100000 + log 2/2))
    ((3+e)*log 2 + log 60 + 2*log 100000 + 2*log 2 - e*log 10000)
    (e*(log 2/2)) (by positivity)
  filter_upwards [h] with k hk
  rw [logInvScale_succ, logInvScale]
  nlinarith only [hk]

end Shortcut
