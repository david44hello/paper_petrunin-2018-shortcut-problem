/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Geodesic

/-! # Intrinsic functoriality under maps defined on the marked sets alone -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- An L-Lipschitz map between the marked subsets of two geodesic spaces
multiplies shortcut distances by at most L. -/
theorem shortcutDist_map_of_geodesics (gx : HasGeodesics X) (gy : HasGeodesics Y)
    {K : Set X} {S : Set Y} (hk : IsClosed K) (hs : IsClosed S) (p q : K)
    (f : K → S) {c : ℝ≥0} (hf : LipschitzWith c f) :
    shortcutDist S (f p) (f q) ≤ c * shortcutDist K p q := by
  classical
  obtain ⟨s,hp,hq,hc⟩ := gx p q
  let seg : Curve p.val q.val := ⟨s,hc.continuousOn,hp,hq⟩
  let _ : Nonempty (ChordTrace K p.val q.val) := ⟨restrictToTrace hk p.property q.property seg⟩
  let φ (x : X) : Y := if h : x ∈ K then f ⟨x,h⟩ else f p
  have eval (x : K) : φ x = (f x : Y) := by simp [φ,x.property]
  have hl : LipschitzOnWith c φ K := by
    intro x hx y hy
    rw [show φ x = (f ⟨x,hx⟩ : Y) from eval ⟨x,hx⟩,
      show φ y = (f ⟨y,hy⟩ : Y) from eval ⟨y,hy⟩]
    exact hf ⟨x,hx⟩ ⟨y,hy⟩
  have hm : MapsTo φ K S := fun x hx => by simp [φ,hx]
  rw [shortcutDist_eq_intrinsic_of_geodesics gy hs (f p).property (f q).property,
    shortcutDist_eq_intrinsic_of_geodesics gx hk p.property q.property, ← eval p, ← eval q]
  change _ ≤ c * ⨅ a : ChordTrace K p.val q.val, chordSum a.times.carrier a.value
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro a
  let b : ChordTrace S (φ p) (φ q) := ⟨a.times, φ ∘ a.value, hl.continuousOn.comp a.continuous a.maps,
    hm.comp a.maps,congrArg φ a.start,congrArg φ a.finish⟩
  apply (iInf_le (fun t : ChordTrace S (φ p) (φ q) => chordSum t.times.carrier t.value) b).trans
  unfold chordSum
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro g
  have he := a.times.gap_ends g
  exact hl (a.maps he.1) (a.maps he.2)

/-- Two isometric closed marked sets in arbitrary geodesic ambient spaces
carry exactly the same shortcut distance. -/
theorem shortcutDist_isometryEquiv (gx : HasGeodesics X) (gy : HasGeodesics Y)
    {K : Set X} {S : Set Y} (hk : IsClosed K) (hs : IsClosed S)
    (e : K ≃ᵢ S) (p q : K) : shortcutDist S (e p) (e q) = shortcutDist K p q := by
  apply le_antisymm
  · simpa using shortcutDist_map_of_geodesics gx gy hk hs p q e e.isometry.lipschitzWith
  · simpa using shortcutDist_map_of_geodesics gy gx hs hk (e p) (e q) e.symm e.symm.isometry.lipschitzWith

end Shortcut
