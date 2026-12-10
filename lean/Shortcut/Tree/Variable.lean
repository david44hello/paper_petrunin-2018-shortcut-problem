/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tree.Limit
import Mathlib.Tactic.FieldSimp

/-! # The variable-scale surviving-family bound for Corollary 1.1 -/

@[expose] public section
noncomputable section
namespace Shortcut.Tree
open Set
open scoped ENNReal

def variableLeft (k : ℕ) := Tube.a k + 20 * Tube.radius .varying k
def variableRight (k : ℕ) := Tube.b k - 20 * Tube.radius .varying k
def variableRadius (k : ℕ) := ENNReal.ofReal (5 * Tube.radius .varying (k+1))

/-- The next radius shrinks by this integer factor. -/
def refinementRatio (k : ℕ) := 100000 * Tube.zoom .varying (k+1)

/-- Ratio of the first positive-scale radius to the current one. -/
def gapAllowance : ℕ → ℕ
  | 0 => 1
  | k+1 => gapAllowance k * refinementRatio k

private theorem ratio_two (k : ℕ) : 2 ≤ refinementRatio k := by
  have := Tube.zoom_pos .varying (k+1)
  unfold refinementRatio
  omega

private theorem gapAllowance_eq (k : ℕ) :
    (gapAllowance k : ℝ) * (5 * Tube.radius .varying (k+1)) = 5 * Tube.radius .varying 1 := by
  induction k with
  | zero => simp [gapAllowance]
  | succ k ih =>
    rw [← ih, gapAllowance, Nat.cast_mul, Tube.radius]
    simp only [refinementRatio, Nat.cast_mul, Nat.cast_ofNat]
    have h : (Tube.zoom .varying (k+1) : ℝ) ≠ 0 := by exact_mod_cast (Tube.zoom_pos ..).ne'
    field_simp

private theorem allowance_growth (k : ℕ) : k+1 ≤ gapAllowance k := by
  induction k with
  | zero => simp [gapAllowance]
  | succ k ih =>
    have h := Nat.mul_le_mul ih (ratio_two k)
    rw [gapAllowance]
    omega

private theorem variable_counts (k : ℕ) :
    gapAllowance (k+1) + gapAllowance (k+1) ≤ gapAllowance k * (Tube.multiplicity .varying k+1) := by
  rw [gapAllowance, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  simp only [Tube.multiplicity, refinementRatio, Tube.zoom, pow_succ (2 : ℕ) (k+1)]
  omega

abbrev VariableAxis {X : Type*} [PseudoMetricSpace X] (K : Set X) (height : X → ℝ) (k : ℕ) :=
  AxisStage K height (variableLeft k) (variableRight k) (Tube.a (k+1)) (Tube.b (k+1))
    (20 * Tube.radius .varying (k+1)) (variableRadius k) (Tube.multiplicity .varying k + 1)

/-- The variable construction has the smaller initial obstruction 2.5 × 10⁻⁹.
The only geometric premises are the stage projections, separation and itineraries. -/
theorem variable_axis_lower_bound_of_cross {X : Type*} [PseudoMetricSpace X] {K : Set X} {p q : X}
    (hK : IsClosed K) (hpK : p ∈ K) (hqK : q ∈ K) {height : X → ℝ}
    (hh : ContinuousOn height K) (root : Across (variableLeft 0) (variableRight 0) (height p) (height q))
    (D : ∀ k, VariableAxis K height k) :
    (∀ a : ChordTrace K p q, ENNReal.ofReal (5 / 2000000000) ≤ chordSum a.times.carrier a.value) ∧
      ENNReal.ofReal (5 / 2000000000) ≤ shortcutDist K p q := by
  have hr (k) : 0 < variableRadius k := ENNReal.ofReal_pos.mpr
    (mul_pos (by norm_num) (Tube.radius_pos ..))
  have scales (k) : variableRadius 0 ≤ (gapAllowance k : ℝ≥0∞) * variableRadius k := by
    have h := congrArg ENNReal.ofReal (gapAllowance_eq k)
    simpa [variableRadius, ENNReal.ofReal_mul (Nat.cast_nonneg (gapAllowance k) (α := ℝ))] using h.ge
  have width (k) : (0.39 : ℝ) ≤ variableRight k - variableLeft k := by
    have hc := (Tube.plane_clearance .varying k).1
    have ha := (Tube.planes_order k).2.2.1
    have hp' := Tube.radius_pos .varying k
    unfold variableRight variableLeft Tube.b
    linarith
  have allTraces (a : ChordTrace K p q) :
      ENNReal.ofReal (5 / 2000000000) ≤ chordSum a.times.carrier a.value := by
    have start : Across (variableLeft 0) (variableRight 0) (height (a.value 0)) (height (a.value 1)) := by
      simpa only [a.start,a.finish] using root
    have h := chord_floor_of_counts a.times.closed a.times.subset_time a.times.zero_mem a.times.one_mem
      a.continuous a.maps hh variableLeft variableRight variableRadius hr gapAllowance
      (fun k => Tube.multiplicity .varying k + 1) gapAllowance le_rfl variable_counts
      (fun k => (Nat.le_succ k).trans (allowance_growth k)) scales start (by norm_num : 0 < (0.39:ℝ))
      width (fun k => (D k).cuts (hr k))
    convert h using 1
    norm_num [variableRadius,Tube.radius,Tube.zoom]
  exact ⟨allTraces,(le_iInf allTraces).trans (intrinsicDist_le_shortcutDist hK hpK hqK)⟩

theorem variable_axis_lower_bound {X : Type*} [PseudoMetricSpace X] {K : Set X} {p q : X}
    (hK : IsClosed K) (hpK : p ∈ K) (hqK : q ∈ K) {height : X → ℝ}
    (hh : ContinuousOn height K) (hp : height p = 0) (hq : height q = 1)
    (D : ∀ k, VariableAxis K height k) :
    (∀ a : ChordTrace K p q, ENNReal.ofReal (5 / 2000000000) ≤ chordSum a.times.carrier a.value) ∧
      ENNReal.ofReal (5 / 2000000000) ≤ shortcutDist K p q := by
  apply variable_axis_lower_bound_of_cross hK hpK hqK hh _ D
  rw [hp,hq]
  left
  norm_num [variableLeft,variableRight,Tube.a,Tube.b,Tube.radius]

end Shortcut.Tree
