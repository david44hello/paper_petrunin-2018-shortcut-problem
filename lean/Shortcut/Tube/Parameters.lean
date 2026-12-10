/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The fixed and varying normal-disk scales of Section 2 -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

inductive Regime | fixed | varying deriving DecidableEq

/-- At the step from stage `k` to stage `k+1` the square has `1250 * zoom` cells per side. -/
def zoom : Regime → ℕ → ℕ
  | .fixed, _ => 1
  | .varying, k => 2^(k+1)

def width (g : Regime) (k : ℕ) := 1250 * zoom g k

def multiplicity : Regime → ℕ → ℕ
  | .fixed, _ => 500000
  | .varying, k => 600000 * 2^(k+1)

def radius (g : Regime) : ℕ → ℝ
  | 0 => 1 / 10000
  | k+1 => radius g k / (100000 * (zoom g k : ℝ))

theorem zoom_pos (g : Regime) (k : ℕ) : 0 < zoom g k := by
  cases g <;> simp [zoom]

theorem width_pos (g : Regime) (k : ℕ) : 0 < width g k :=
  Nat.mul_pos (Nat.succ_pos _) (zoom_pos ..)

theorem packing_capacity (g : Regime) (k : ℕ) :
    2 * multiplicity g k + 1 ≤ width g k * width g k := by
  have hcast : ((2 * multiplicity g k + 1 : ℕ) : ℝ) ≤ ((width g k * width g k : ℕ) : ℝ) := by
    cases g with
    | fixed =>
      simp only [multiplicity, width, zoom]
      push_cast
      norm_num
    | varying =>
      simp only [multiplicity, width, zoom]
      push_cast
      have h : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
  exact_mod_cast hcast

theorem radius_pos (g : Regime) (k : ℕ) : 0 < radius g k := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih =>
    exact div_pos ih (mul_pos (by norm_num) (by exact_mod_cast zoom_pos g k))

theorem width_scale (g : Regime) (k : ℕ) :
    80 * (width g k : ℝ) * radius g (k+1) = radius g k := by
  have hz : (zoom g k : ℝ) ≠ 0 := by exact_mod_cast (zoom_pos g k).ne'
  simp only [width, Nat.cast_mul, Nat.cast_ofNat, radius]
  field_simp
  ring

theorem radius_contract (g : Regime) (k : ℕ) :
    100000 * radius g (k+1) ≤ radius g k := by
  have h : (1 : ℝ) ≤ zoom g k := by exact_mod_cast zoom_pos g k
  have he := width_scale g k
  simp [width] at he
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (radius_pos g (k+1)).le]

def a (k : ℕ) : ℝ := 3/10 - (1/10) * (1/2)^k
def b (k : ℕ) : ℝ := 1 - a k
def c (k : ℕ) : ℝ := 35/100 - (4/100) * (1/2)^k
def d (k : ℕ) : ℝ := 1 - c k

theorem planes_order (k : ℕ) :
    0 < a k ∧ a k < a (k+1) ∧ a (k+1) < 3/10 ∧
    3/10 < c k ∧ c k < c (k+1) ∧ c (k+1) < 35/100 ∧
    65/100 < d (k+1) ∧ d (k+1) < d k ∧ d k < 7/10 ∧
    7/10 < b (k+1) ∧ b (k+1) < b k ∧ b k < 1 := by
  have hp : 0 < (1/2 : ℝ)^k := by positivity
  have hu : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [a,b,c,d,pow_succ]
  constructor <;> repeat' apply And.intro
  all_goals linarith

theorem plane_clearance (g : Regime) (k : ℕ) :
    500 * radius g k ≤ a (k+1) - a k ∧ 200 * radius g k ≤ c (k+1) - c k := by
  have h (j : ℕ) : radius g j ≤ (1/10000 : ℝ) * (1/2)^j := by
    induction j with
    | zero => simp [radius]
    | succ j ih =>
      rw [pow_succ]
      linarith [radius_contract g j, radius_pos g (j+1)]
  simp only [a,c,pow_succ]
  constructor <;> linarith [h k]

end Shortcut.Tube
