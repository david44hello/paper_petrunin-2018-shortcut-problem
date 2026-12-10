/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Refinement
public import Shortcut.Metric.Chords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Interpolation by unrelated geodesics across the gaps of a time trace -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Metric
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- A constant-speed minimizing segment can be chosen for each pair.
Only values at times in the closed unit interval are relevant. -/
def HasGeodesics (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ f : ℝ → X, f 0 = x ∧ f 1 = y ∧ LipschitzOnWith (nndist x y) f time

/-- Straight-line segments realize the geodesic hypothesis in every real normed space. -/
theorem hasGeodesics_normed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : HasGeodesics E := by
  intro x y
  let f (t : ℝ) := x + t • (y-x)
  refine ⟨f,by simp [f],by simp [f],?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a _ b _
  have h : f a - f b = (a-b) • (y-x) := by dsimp [f]; module
  rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,← dist_eq_norm,dist_comm y x,Real.dist_eq,coe_nndist]
  exact le_of_eq (mul_comm _ _)

namespace TimeTrace
variable (C : TimeTrace) (σ : ℝ → X)

private def rate (g : Gap C.carrier) : ℝ≥0 :=
  ⟨dist (σ g.val.1) (σ g.val.2)/(g.val.2-g.val.1),
    div_nonneg dist_nonneg (sub_pos.mpr g.property.2.2.1).le⟩

private theorem geodesic_gap (geo : HasGeodesics X) (g : Gap C.carrier) :
    ∃ f : ℝ → X, f g.val.1 = σ g.val.1 ∧ f g.val.2 = σ g.val.2 ∧
      LipschitzOnWith (C.rate σ g) f (Icc g.val.1 g.val.2) := by
  obtain ⟨c,cl,cr,hc⟩ := geo (σ g.val.1) (σ g.val.2)
  let w (x : ℝ) := (x-g.val.1)/(g.val.2-g.val.1)
  have hd := sub_pos.mpr g.property.2.2.1
  have htime {x} (hx : x ∈ Icc g.val.1 g.val.2) : w x ∈ time :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right hx.2 _)⟩
  refine ⟨c ∘ w, by simpa [w] using cl, by simpa [w,hd.ne'] using cr, ?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have h := hc.dist_le_mul _ (htime hx) _ (htime hy)
  apply h.trans
  simp only [coe_nndist, Real.dist_eq, w, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos hd]
  change _ ≤ (dist _ _ / _) * _
  exact le_of_eq (by ring)

private def fill (geo : HasGeodesics X) (g : Gap C.carrier) :=
  (C.geodesic_gap σ geo g).choose

private def interpolate (geo : HasGeodesics X) (t : ℝ) : X := by
  classical
  exact if h : t ∈ time ∧ t ∉ C.carrier then C.fill σ geo (C.gapAt h.1 h.2) t else σ t

private theorem interpolate_eq (geo : HasGeodesics X) {t : ℝ} (ht : t ∈ C.carrier) :
    C.interpolate σ geo t = σ t := by simp [interpolate,ht]

private theorem interpolate_gap (geo : HasGeodesics X) (g : Gap C.carrier) :
    EqOn (C.interpolate σ geo) (C.fill σ geo g) (Icc g.val.1 g.val.2) := by
  intro x hx
  have sp := (C.geodesic_gap σ geo g).choose_spec
  rcases hx.1.eq_or_lt with e|hl
  · rw [← e, C.interpolate_eq σ geo (C.gap_ends g).1]; exact sp.1.symm
  rcases hx.2.eq_or_lt with e|hr
  · rw [e, C.interpolate_eq σ geo (C.gap_ends g).2]; exact sp.2.1.symm
  have ht : x ∈ time := ⟨g.property.1.1.trans hl.le,hr.le.trans g.property.2.1.2⟩
  have hn := Set.disjoint_left.mp g.property.2.2.2.2.2 (show x ∈ Ioo _ _ from ⟨hl,hr⟩)
  have eg : C.gapAt ht hn = g := Subtype.ext (Prod.ext
    (C.gap_locally_constant g ⟨hl,hr⟩).1 (C.gap_locally_constant g ⟨hl,hr⟩).2)
  simp [interpolate, ht, hn, eg]

private theorem interpolate_lipschitz (geo : HasGeodesics X) (g : Gap C.carrier) :
    LipschitzOnWith (C.rate σ g) (C.interpolate σ geo) (Icc g.val.1 g.val.2) := by
  intro x hx y hy
  rw [C.interpolate_gap σ geo g hx, C.interpolate_gap σ geo g hy]
  exact (C.geodesic_gap σ geo g).choose_spec.2.2 hx hy

/-- On a compact trace, an arbitrarily small additive error suffices for a
global linear bound on the modulus of continuity. -/
private theorem trace_modulus (hσ : ContinuousOn σ C.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ C.carrier, ∀ y ∈ C.carrier,
      dist (σ x) (σ y) ≤ ε + L * dist x y := by
  have hc := isCompact_Icc.of_isClosed_subset C.closed C.subset_time
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hσ) ε hε
  let M := diam (σ '' C.carrier) + 1
  have hM : 0 < M := by dsimp [M]; linarith [diam_nonneg (s := σ '' C.carrier)]
  refine ⟨M/δ,div_pos hM hδ,?_⟩
  intro x hx y hy
  by_cases hd : dist x y < δ
  · exact (h x hx y hy hd).le.trans (le_add_of_nonneg_right (mul_nonneg (div_pos hM hδ).le dist_nonneg))
  have hxy := dist_le_diam_of_mem (hc.image_of_continuousOn hσ).isBounded
    (mem_image_of_mem σ hx) (mem_image_of_mem σ hy)
  have hb := mul_le_mul_of_nonneg_left (le_of_not_gt hd) (div_pos hM hδ).le
  rw [div_mul_cancel₀ M hδ.ne'] at hb
  dsimp [M] at hb
  linarith

private theorem endpoint_estimate {a b x u D L ε : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hε : 0 ≤ ε)
    (hD : D ≤ ε + L*(b-a)) (hu : u ≤ D/(b-a)*(x-a)) :
    u ≤ ε + L*(x-a) := by
  have hd := sub_pos.mpr hab
  have he := mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr hx.1)
  have hu' : u*(b-a) ≤ D*(x-a) := by
    apply (le_div_iff₀ hd).mp
    convert hu using 1
    ring
  apply (le_of_mul_le_mul_right _ hd)
  nlinarith only [hu',he,mul_nonneg hε (sub_nonneg.mpr hx.2)]

private theorem interpolate_trace_estimate (geo : HasGeodesics X) {ε L : ℝ}
    (he : 0 < ε) (hσ : ∀ x ∈ C.carrier, ∀ y ∈ C.carrier, dist (σ x) (σ y) ≤ ε+L*dist x y)
    {x t : ℝ} (hx : x ∈ time) (ht : t ∈ C.carrier) :
    dist (C.interpolate σ geo x) (σ t) ≤ 2*ε + L*dist x t := by
  by_cases xc : x ∈ C.carrier
  · rw [C.interpolate_eq σ geo xc]
    linarith [hσ x xc t ht]
  let g := C.gapAt hx xc
  have hin : x ∈ Ioo g.val.1 g.val.2 := C.in_open_gap hx xc
  have hd := g.property.2.2.1
  have ends := C.gap_ends g
  have hD := hσ _ ends.1 _ ends.2
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hd.le),neg_sub] at hD
  rcases le_or_gt t g.val.1 with lt|tl
  · have h := (C.interpolate_lipschitz σ geo g).dist_le_mul _ (Ioo_subset_Icc_self hin) _
      (left_mem_Icc.mpr hd.le)
    rw [C.interpolate_eq σ geo ends.1, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hin.1.le)] at h
    have bnd := endpoint_estimate hd (Ioo_subset_Icc_self hin) he.le hD h
    have rem := hσ _ ends.1 t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lt)] at rem
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lt.trans hin.1.le))]
    nlinarith only [dist_triangle (C.interpolate σ geo x) (σ g.val.1) (σ t), bnd, rem]
  by_cases tr : g.val.2 ≤ t
  · have h := (C.interpolate_lipschitz σ geo g).dist_le_mul _ (Ioo_subset_Icc_self hin) _
      (right_mem_Icc.mpr hd.le)
    rw [C.interpolate_eq σ geo ends.2, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hin.2.le),neg_sub] at h
    have h' : -x ∈ Icc (-g.val.2) (-g.val.1) := ⟨neg_le_neg hin.2.le,neg_le_neg hin.1.le⟩
    have e1 : -g.val.1-(-g.val.2) = g.val.2-g.val.1 := by ring
    have e2 : -x-(-g.val.2) = g.val.2-x := by ring
    have bnd := endpoint_estimate (D := dist (σ g.val.1) (σ g.val.2)) (L := L)
      (u := dist (C.interpolate σ geo x) (σ g.val.2)) (neg_lt_neg hd) h' he.le
      (by rwa [e1]) (by rw [e1,e2]; exact h)
    rw [e2] at bnd
    have rem := hσ _ ends.2 t ht
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr tr),neg_sub] at rem
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hin.2.le.trans tr)),neg_sub]
    nlinarith only [dist_triangle (C.interpolate σ geo x) (σ g.val.2) (σ t), bnd, rem]
  exact False.elim (Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨tl,lt_of_not_ge tr⟩ ht)

private theorem continuous_interpolate (geo : HasGeodesics X) (hσ : ContinuousOn σ C.carrier) :
    ContinuousOn (C.interpolate σ geo) time := by
  intro t ht
  by_cases h : t ∈ C.carrier
  · apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨L,hL,hmod⟩ := C.trace_modulus σ hσ (show 0 < ε/4 by positivity)
    refine ⟨ε/(2*L),by positivity,?_⟩
    intro x hx hdist
    rw [C.interpolate_eq σ geo h]
    have hb := C.interpolate_trace_estimate σ geo (by positivity : 0 < ε/4) hmod hx h
    have hn := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp hdist
    linarith only [hb, hn]
  · let g := C.gapAt ht h
    have hg : t ∈ Ioo g.val.1 g.val.2 := C.in_open_gap ht h
    exact ((C.interpolate_lipschitz σ geo g).continuousOn.continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hg) Ioo_subset_Icc_self)).continuousWithinAt

private theorem geodesic_fiber_le (geo : HasGeodesics X) (g : Gap C.carrier) {D : TimeTrace} (hCD : C.carrier ⊆ D.carrier) :
    (∑' i : (parentGap hCD) ⁻¹' {g}, eVariationOn (C.interpolate σ geo) (Icc i.val.val.1 i.val.val.2))
      ≤ edist (σ g.val.1) (σ g.val.2) := by
  calc
    _ ≤ ∑' i : (parentGap hCD) ⁻¹' {g},
        (C.rate σ g : ℝ≥0∞) * ENNReal.ofReal (i.val.val.2-i.val.val.1) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have h := parentGap_contains hCD i.val
      have he : parentGap hCD i.val = g := i.property
      rw [he] at h
      have hm : MapsTo id (Icc i.val.val.1 i.val.val.2) (Icc g.val.1 g.val.2) :=
        fun _ hx => ⟨h.1.trans hx.1,hx.2.trans h.2⟩
      simpa only [Function.comp_id,eVariationOn_id_Icc] using
        (C.interpolate_lipschitz σ geo g).comp_eVariationOn_le hm
    _ ≤ (C.rate σ g : ℝ≥0∞) * ENNReal.ofReal (g.val.2-g.val.1) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact total_fiber_length_le hCD g
    _ = _ := by
      let s := C.rate σ g
      let d := g.val.2-g.val.1
      have hprod : (s : ℝ)*d = dist (σ g.val.1) (σ g.val.2) :=
        div_mul_cancel₀ _ (sub_pos.mpr g.property.2.2.1).ne'
      calc
        (s : ℝ≥0∞)*ENNReal.ofReal d = ENNReal.ofReal (s : ℝ)*ENNReal.ofReal d :=
          congrArg (· * ENNReal.ofReal d) (ENNReal.ofReal_coe_nnreal (p := s)).symm
        _ = ENNReal.ofReal ((s : ℝ)*d) := (ENNReal.ofReal_mul s.property).symm
        _ = _ := by rw [hprod, edist_dist]

end TimeTrace

/-- Any closed subset of a geodesic metric space has the same shortcut
distance as its intrinsic gap-chord formula, including nonrectifiable paths.
The geodesics in different gaps may be chosen independently. -/
theorem shortcutDist_eq_intrinsic_of_geodesics (geo : HasGeodesics X)
    {K : Set X} (hK : IsClosed K) {p q : X} (hp : p ∈ K) (hq : q ∈ K) :
    shortcutDist K p q = intrinsicDist K p q := by
  refine le_antisymm (le_iInf fun a => ?_) (intrinsicDist_le_shortcutDist hK hp hq)
  let γ : Curve p q := ⟨a.times.interpolate a.value geo, a.times.continuous_interpolate a.value geo a.continuous,
    (a.times.interpolate_eq a.value geo a.times.zero_mem).trans a.start,
    (a.times.interpolate_eq a.value geo a.times.one_mem).trans a.finish⟩
  apply (iInf_le (fun c : Curve p q => outsideLength K c.val) γ).trans
  let D := (restrictToTrace hK hp hq γ).times
  have sub : a.times.carrier ⊆ D.carrier := by
    intro t ht
    refine ⟨a.times.subset_time ht, ?_⟩
    change a.times.interpolate a.value geo t ∈ K
    rw [a.times.interpolate_eq a.value geo ht]
    exact a.maps ht
  change (∑' i : Gap D.carrier, eVariationOn (a.times.interpolate a.value geo) (Icc i.val.1 i.val.2)) ≤ _
  rw [← ENNReal.tsum_fiberwise _ (TimeTrace.parentGap sub)]
  exact ENNReal.tsum_le_tsum fun g => a.times.geodesic_fiber_le a.value geo g sub

end Shortcut
