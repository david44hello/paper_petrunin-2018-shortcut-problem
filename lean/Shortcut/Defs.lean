/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Outside length and the shortcut distance -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal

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

def chordSum {X : Type*} [PseudoEMetricSpace X] (C : Set ℝ) (σ : ℝ → X) : ℝ≥0∞ :=
  ∑' g : Gap C, edist (σ g.val.1) (σ g.val.2)

end Shortcut
