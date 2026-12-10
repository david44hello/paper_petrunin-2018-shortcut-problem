/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Euclidean counterexamples to the shortcut property -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal NNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube {n : ℕ} : Set (Space n) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

def time : Set ℝ := Icc 0 1

/-- Endpoints of a maximal excursion off a closed trace in the time interval.
A component touching an endpoint of the time interval is truncated there. -/
def Gap (C : Set ℝ) := {g : ℝ × ℝ // g.1 ∈ time ∧ g.2 ∈ time ∧ g.1 < g.2 ∧
  (g.1 ∈ C ∨ g.1 = 0) ∧ (g.2 ∈ C ∨ g.2 = 1) ∧ Disjoint (Ioo g.1 g.2) C}

def traceTimes {X : Type*} (K : Set X) (γ : ℝ → X) := time ∩ γ ⁻¹' K

/-- Sum of the variations on the closures of the excursion intervals. -/
def outsideLength {X : Type*} [PseudoEMetricSpace X] (K : Set X) (γ : ℝ → X) : ℝ≥0∞ :=
  ∑' g : Gap (traceTimes K γ), eVariationOn γ (Icc g.val.1 g.val.2)

def Curve {X : Type*} [TopologicalSpace X] (p q : X) :=
  {γ : ℝ → X // ContinuousOn γ time ∧ γ 0 = p ∧ γ 1 = q}

/-- Petrunin's shortcut cost on continuous curves, allowing infinite variation
and counting only the portion outside K. -/
def shortcutDist {X : Type*} [PseudoEMetricSpace X] (K : Set X) (p q : X) : ℝ≥0∞ :=
  ⨅ γ : Curve p q, outsideLength K γ.val

def zeroPad {m : ℕ} (k : ℕ) (x : Space m) : Space (m+k) :=
  WithLp.toLp 2 (Fin.append (fun i => x i) (fun _ : Fin k => (0 : ℝ)))

section
open Real Filter Metric MeasureTheory
variable {X : Type*} [MetricSpace X]

/-- A finite external ball cover with the stated power bound on its cardinality. -/
def PowerCover (K : Set X) (r d : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → X), (N : ℝ) ≤ r ^ (-d) ∧
    ∀ x ∈ K, ∃ i, dist x (c i) ≤ r

/-- Upper and lower box dimensions in their critical-cover-exponent formulation. -/
def upperBoxDim (K : Set X) : ℝ≥0∞ :=
  ⨅ d : {d : ℝ≥0 // ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d}, (d.val : ℝ≥0∞)

def lowerBoxDim (K : Set X) : ℝ≥0∞ :=
  ⨅ d : {d : ℝ≥0 // ∃ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d}, (d.val : ℝ≥0∞)
end

/-- The same three-dimensional continuum obstructs every continuous route
between its two opposite-face points in each ambient dimension 3 + k. -/
theorem euclidean_shortcut_counterexample :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/1000000000) ≤ shortcutDist K p q ∧
        ∀ k (γ : Curve (zeroPad k p) (zeroPad k q)),
          ENNReal.ofReal (5/1000000000) ≤ outsideLength (zeroPad k '' K) γ.val := by
  sorry

/-- At the critical dimension all three dimensions agree. In every higher
ambient space an attachment confined to the left slab realizes each
prescribed Hausdorff dimension and preserves the same lower bound. -/
theorem critical_dimension_shortcut_counterexample :
    ∃ K : Set (Space 3), IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧
      ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
        ENNReal.ofReal (5/2000000000) ≤ shortcutDist K p q ∧
        dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2 ∧
        ∀ (k : ℕ) (d : ℝ), 2 ≤ d → d ≤ (3+k : ℕ) →
          ∃ A : Set (Space (3+k)), IsCompact A ∧ IsConnected A ∧ A ⊆ cube ∧
            (∀ z ∈ A, z ((0 : Fin 3).castAdd k) ≤ 1/20) ∧ zeroPad k p ∈ A ∧
            dimH A = ENNReal.ofReal d ∧ IsCompact (zeroPad k '' K ∪ A) ∧ IsConnected (zeroPad k '' K ∪ A) ∧
            zeroPad k '' K ∪ A ⊆ cube ∧ dimH (zeroPad k '' K ∪ A) = ENNReal.ofReal d ∧
            ENNReal.ofReal (5/2000000000) ≤ shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q) := by
  sorry

end Shortcut
