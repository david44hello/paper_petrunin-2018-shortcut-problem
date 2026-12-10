/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.BanakhLimit
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff two-null continua have zero shortcut distance -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Banakh's recursion turns hereditary short chains into arbitrarily cheap
continuous time traces inside the marked set. -/
theorem intrinsicDist_zero_of_hereditarySmallChains {K : Set X}
    (hc : IsCompact K) (hn : IsConnected K) (chains : Banakh.HereditarySmallChains K)
    {p q : X} (hp : p ∈ K) (hq : q ∈ K) : intrinsicDist K p q = 0 := by
  classical
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let base : Banakh.Cell X := ⟨(0,p),(1,q),zero_lt_one,K,hc,hn,hp,hq⟩
  let Good := {P : Banakh.Partition X // P.valid (ε:ℝ) ∧ ∀ z ∈ P.graph, z.2 ∈ K}
  let root : Good := ⟨.one base,trivial,fun _ hz => hz.2⟩
  have ref (k : ℕ) (P : Good) : ∃ Q : Good, Banakh.Refines Q.val P.val ∧ Q.val.mesh ((1/2:ℝ)^k) := by
    obtain ⟨Q,r,v,m⟩ := Banakh.refine_partition chains (by exact_mod_cast hε) _ P.property.1
      P.property.2 (by positivity : 0 < (1/2:ℝ)^k)
    exact ⟨⟨Q,v,fun z hz => P.property.2 z (r.2.2.1 hz)⟩,r,m⟩
  let levels : ℕ → Good := Nat.rec root (fun k P => (ref k P).choose)
  have step (k : ℕ) : Banakh.Refines (levels (k+1)).val (levels k).val ∧
      (levels (k+1)).val.mesh ((1/2:ℝ)^k) := (ref k (levels k)).choose_spec
  obtain ⟨a,bnd⟩ := Banakh.trace_of_partitions (K := K) (B := (ε:ℝ)) (by positivity)
    (fun k => (levels k).val) (fun k => (levels k).property.1) (fun k => (step k).1)
    (fun k => (step k).2) (p := p) (q := q) rfl rfl (levels 0).property.2
  simpa [intrinsicDist] using (iInf_le (fun t : ChordTrace K p q => chordSum t.times.carrier t.value) a).trans bnd

variable [MeasurableSpace X] [BorelSpace X]

/-- Intrinsic chord cost vanishes on every Hausdorff two-null metric continuum. -/
theorem intrinsicDist_zero_of_hausdorff_two_null {K : Set X}
    (hc : IsCompact K) (hn : IsConnected K) (hnul : μH[2] K = 0)
    {p q : X} (hp : p ∈ K) (hq : q ∈ K) : intrinsicDist K p q = 0 := by
  apply intrinsicDist_zero_of_hereditarySmallChains hc hn _ hp hq
  exact fun _ hC hcomp hconn a b _ _ he hη =>
    subcontinuum_smallChain hnul hC hcomp hconn a b he hη

/-- The Hausdorff two-null case of Petrunin's question in a geodesic ambient
metric space. The infimum ranges over all continuous connecting curves. -/
theorem shortcutDist_zero_of_hausdorff_two_null (geo : HasGeodesics X) {K : Set X}
    (hc : IsCompact K) (hn : IsConnected K) (hnul : μH[2] K = 0)
    {p q : X} (hp : p ∈ K) (hq : q ∈ K) : shortcutDist K p q = 0 :=
  (shortcutDist_eq_intrinsic_of_geodesics geo hc.isClosed hp hq).trans
    (intrinsicDist_zero_of_hausdorff_two_null hc hn hnul hp hq)


/-- Positive shortcut distance forces Hausdorff dimension at least two. -/
theorem two_le_dimH_of_shortcutDist_pos (geo : HasGeodesics X) {K : Set X}
    (hc : IsCompact K) (hn : IsConnected K) {p q : X} (hp : p ∈ K) (hq : q ∈ K)
    (hpos : 0 < shortcutDist K p q) : 2 ≤ dimH K := by
  have hnul : μH[2] K ≠ 0 := fun hz =>
    hpos.ne' (shortcutDist_zero_of_hausdorff_two_null geo hc hn hz hp hq)
  simpa using (le_dimH_of_hausdorffMeasure_ne_zero (d := (2 : ℝ≥0)) (by simpa using hnul))

end Shortcut
