/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tree.Variable
public import Shortcut.Metric.Attachment

/-! # Stability of the variable-scale lower bound under left-face attachments -/

@[expose] public section
noncomputable section
namespace Shortcut.Tree
open Set
open scoped ENNReal

/-- Adding any closed set in the slab of heights at most 0.05 preserves the
full 2.5 × 10⁻⁹ obstruction supplied by the variable stage axes. -/
theorem attachment_variable_lower {X : Type*} [MetricSpace X] {K A : Set X} {p q : X}
    (hk : IsClosed K) (ha : IsClosed A) (hp : p ∈ A) (hq : q ∈ K)
    (height : X → ℝ) (hl : LipschitzWith 1 height) (right : height q = 1)
    (left : ∀ x ∈ A, height x ≤ 0.05) (D : ∀ k, VariableAxis K height k) :
    ENNReal.ofReal (5/2000000000) ≤ shortcutDist (K ∪ A) p q := by
  apply shortcutDist_union_lower hk ha hp hq
  intro x hx y hy hxy
  have small : dist x y < (5/2000000000 : ℝ) := by
    rw [edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hxy
  have hd : |height y - height x| ≤ dist x y := by
    simpa [Real.dist_eq,dist_comm y x] using hl.dist_le_mul y x
  have cross : Across (variableLeft 0) (variableRight 0) (height y) (height q) := by
    left
    rw [right]
    norm_num [variableLeft,variableRight,Tube.a,Tube.b,Tube.radius]
    linarith [left x hx,(abs_le.mp hd).2]
  exact le_iInf (variable_axis_lower_bound_of_cross hk hy hq hl.continuous.continuousOn cross D).1

end Shortcut.Tree
