/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Refinement
public import Shortcut.Metric.Chords
import Mathlib.Tactic.Module

/-! # Affine extension realizes the intrinsic chord cost as an ambient distance -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TimeTrace
variable (C : TimeTrace) (σ : ℝ → E) (g : Gap C.carrier)

theorem extend_closed_gap {t : ℝ} (ht : t ∈ Icc g.val.1 g.val.2) :
    C.extend σ t = blend (σ g.val.1) (σ g.val.2) ((t-g.val.1)/(g.val.2-g.val.1)) := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, C.extend_eq σ (C.gap_ends g).1, blend]
  rcases ht.2.eq_or_lt with e | e
  · simp [e, C.extend_eq σ (C.gap_ends g).2, blend, (sub_pos.mpr g.property.2.2.1).ne']
  exact C.extend_on_gap σ g ⟨h,e⟩

def gapSlope : ℝ≥0 :=
  ⟨dist (σ g.val.1) (σ g.val.2) / (g.val.2-g.val.1),
    div_nonneg dist_nonneg (sub_nonneg.mpr g.property.2.2.1.le)⟩

theorem lipschitzOn_extend_gap :
    LipschitzOnWith (C.gapSlope σ g) (C.extend σ) (Icc g.val.1 g.val.2) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have hdiff : C.extend σ x - C.extend σ y =
      ((x-y)/(g.val.2-g.val.1)) • (σ g.val.2 - σ g.val.1) := by
    rw [C.extend_closed_gap σ g hx, C.extend_closed_gap σ g hy, blend, blend]
    module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (sub_pos.mpr g.property.2.2.1), ← dist_eq_norm, dist_comm (σ g.val.2), Real.dist_eq]
  change _ ≤ (dist (σ g.val.1) (σ g.val.2) / (g.val.2-g.val.1)) * _
  exact le_of_eq (by ring)

theorem fiber_variation_le {D : TimeTrace} (hCD : C.carrier ⊆ D.carrier) :
    (∑' i : (parentGap hCD) ⁻¹' {g}, eVariationOn (C.extend σ) (Icc i.val.val.1 i.val.val.2))
      ≤ edist (σ g.val.1) (σ g.val.2) := by
  calc
    _ ≤ ∑' i : (parentGap hCD) ⁻¹' {g},
        (C.gapSlope σ g : ℝ≥0∞) * ENNReal.ofReal (i.val.val.2-i.val.val.1) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have h := parentGap_contains hCD i.val
      have he : parentGap hCD i.val = g := i.property
      rw [he] at h
      have hm : MapsTo id (Icc i.val.val.1 i.val.val.2) (Icc g.val.1 g.val.2) :=
        fun _ hx => ⟨h.1.trans hx.1,hx.2.trans h.2⟩
      simpa only [Function.comp_id,eVariationOn_id_Icc] using
        (C.lipschitzOn_extend_gap σ g).comp_eVariationOn_le hm
    _ ≤ (C.gapSlope σ g : ℝ≥0∞) * ENNReal.ofReal (g.val.2-g.val.1) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact total_fiber_length_le hCD g
    _ = _ := by
      let s := C.gapSlope σ g
      let d := g.val.2-g.val.1
      have hprod : (s : ℝ)*d = dist (σ g.val.1) (σ g.val.2) :=
        div_mul_cancel₀ _ (sub_pos.mpr g.property.2.2.1).ne'
      calc
        (s : ℝ≥0∞)*ENNReal.ofReal d = ENNReal.ofReal (s : ℝ)*ENNReal.ofReal d :=
          congrArg (· * ENNReal.ofReal d) (ENNReal.ofReal_coe_nnreal (p := s)).symm
        _ = ENNReal.ofReal ((s : ℝ)*d) := (ENNReal.ofReal_mul s.property).symm
        _ = _ := by rw [hprod, edist_dist]

end TimeTrace

theorem outsideLength_extend_le {K : Set E} (hK : IsClosed K) {p q : E}
    (a : ChordTrace K p q) :
    outsideLength K (a.times.extend a.value) ≤ chordSum a.times.carrier a.value := by
  let γ : Curve p q := ⟨a.times.extend a.value, a.times.continuousOn_extend a.continuous,
    (a.times.extend_eq a.value a.times.zero_mem).trans a.start,
    (a.times.extend_eq a.value a.times.one_mem).trans a.finish⟩
  have hp : p ∈ K := a.start ▸ a.maps a.times.zero_mem
  have hq : q ∈ K := a.finish ▸ a.maps a.times.one_mem
  let D := (restrictToTrace hK hp hq γ).times
  have sub : a.times.carrier ⊆ D.carrier := by
    intro t ht
    refine ⟨a.times.subset_time ht, ?_⟩
    change a.times.extend a.value t ∈ K
    rw [a.times.extend_eq a.value ht]
    exact a.maps ht
  change (∑' i : Gap D.carrier, eVariationOn (a.times.extend a.value) (Icc i.val.1 i.val.2)) ≤ _
  rw [← ENNReal.tsum_fiberwise _ (TimeTrace.parentGap sub)]
  exact ENNReal.tsum_le_tsum fun g => a.times.fiber_variation_le a.value g sub

/-- The shortcut distance of a closed subset of a real normed space depends only
on distances within the marked subset. Curves of infinite length are allowed. -/
theorem shortcutDist_eq_intrinsicDist {K : Set E} (hK : IsClosed K) {p q : E}
    (hp : p ∈ K) (hq : q ∈ K) : shortcutDist K p q = intrinsicDist K p q := by
  refine le_antisymm (le_iInf fun a => ?_) (intrinsicDist_le_shortcutDist hK hp hq)
  let γ : Curve p q := ⟨a.times.extend a.value, a.times.continuousOn_extend a.continuous,
    (a.times.extend_eq a.value a.times.zero_mem).trans a.start,
    (a.times.extend_eq a.value a.times.one_mem).trans a.finish⟩
  exact (iInf_le (fun c : Curve p q => outsideLength K c.val) γ).trans
    (outsideLength_extend_le hK a)

end Shortcut
