/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Scales
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Covers at every radius for the variable-scale tubes -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Real Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- A finite external ball cover with the stated power bound on its cardinality. -/
def PowerCover (K : Set X) (r d : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → X), (N : ℝ) ≤ r ^ (-d) ∧
    ∀ x ∈ K, ∃ i, dist x (c i) ≤ r

/-- The corresponding numerical bound for Mathlib's external covering number. -/
theorem PowerCover.externalCoveringNumber_le {K : Set X} {r d : ℝ} (hr : 0 ≤ r)
    (h : PowerCover K r d) :
    externalCoveringNumber ⟨r,hr⟩ K ≤ (⌊r ^ (-d)⌋₊ : ℕ) := by
  obtain ⟨N,c,hN,hc⟩ := h
  have cover : IsCover ⟨r,hr⟩ K (range c) := by
    apply isCover_iff_subset_iUnion_closedBall.mpr
    intro x hx
    obtain ⟨i,hi⟩ := hc x hx
    exact mem_iUnion₂.mpr ⟨c i,⟨i,rfl⟩,hi⟩
  calc
    _ ≤ (range c).encard := cover.externalCoveringNumber_le_encard
    _ ≤ N := by simpa [ENat.card_eq_coe_fintype_card] using
                  (Set.encard_image_le (f := c) (s := univ))
    _ ≤ _ := by exact_mod_cast Nat.le_floor hN

/-- Upper and lower box dimensions in their critical-cover-exponent formulation. -/
def upperBoxDim (K : Set X) : ℝ≥0∞ :=
  ⨅ d : {d : ℝ≥0 // ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d}, (d.val : ℝ≥0∞)

def lowerBoxDim (K : Set X) : ℝ≥0∞ :=
  ⨅ d : {d : ℝ≥0 // ∃ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d}, (d.val : ℝ≥0∞)

/-- A radius-s tube about a length-L unit-speed curve can be sampled along its
axis. The centres at multiples of s stay inside the parameter interval. -/
theorem cover_curve_tube (K : Set X) {s L : ℝ} (hs : 0 < s)
    (g : ℝ → X) (hg : LipschitzOnWith 1 g (Icc 0 L))
    (hK : ∀ x ∈ K, ∃ t ∈ Icc 0 L, dist x (g t) ≤ s) :
    ∃ c : Fin (⌊L/s⌋₊+1) → X, ∀ x ∈ K, ∃ i, dist x (c i) ≤ 2*s := by
  refine ⟨fun i => g (i.val * s), ?_⟩
  intro x hx
  obtain ⟨t,ht,hxt⟩ := hK x hx
  let j := ⌊t/s⌋₊
  have hj : j ≤ ⌊L/s⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hs.le)
  have hl : (j:ℝ)*s ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht.1 hs.le))
  have hu : t ≤ (j+1:ℝ)*s := ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)).le
  refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
  have ht' : (j:ℝ)*s ∈ Icc 0 L := ⟨by positivity, hl.trans ht.2⟩
  have hg' := hg.dist_le_mul t ht ((j:ℝ)*s) ht'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)] at hg'
  simp only [NNReal.coe_one, one_mul] at hg'
  exact (dist_triangle x (g t) _).trans (by dsimp; linarith)

private theorem next_stage {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : r < 2*stageScale N) :
    ∃ k ≥ N, 2*stageScale (k+1) ≤ r ∧ r ≤ 2*stageScale k := by
  have ht : Tendsto (fun k => 2 * stageScale k) atTop (𝓝 0) := by
    simpa using stageScale_tendsto.const_mul 2
  have hex : ∃ j, 2*stageScale j < r := (ht.eventually (gt_mem_nhds hr)).exists
  classical
  let j := Nat.find hex
  have hj : 2*stageScale j < r := Nat.find_spec hex
  have hNj : N < j := by
    by_contra! hh
    linarith [stageScale_antitone hh]
  cases eqj : j with
  | zero => omega
  | succ k =>
    refine ⟨k, by omega, by simpa [eqj] using hj.le, ?_⟩
    exact le_of_not_gt (Nat.find_min hex (show k < j by omega))

private theorem stage_count_le {L : ℕ → ℝ} (h0 : L 0 ≤ 1) (hpos : ∀ k, 0 ≤ L k)
    (hL : ∀ k, L (k+1) ≤ 10 * stageMultiplicity (k+1) * L k) (k : ℕ) :
    (⌊L k / stageScale k⌋₊ : ℝ) + 1 ≤ exp (log 2 + (k:ℝ)*log 60 + 2*logInvScale k) := by
  have hb := scaled_length_bound h0 hL k
  have hlen : L k ≤ (60:ℝ)^k * exp (logInvScale k) := by
    rw [stageScale, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hb
    exact hb
  have hcount := Nat.floor_le (div_nonneg (hpos k) (stageScale_pos k).le)
  rw [stageScale, exp_neg, div_inv_eq_mul] at hcount
  have hd : 1 ≤ exp (logInvScale k) := one_le_exp (logInvScale_nonneg k)
  have h60 : 1 ≤ (60:ℝ)^k := one_le_pow₀ (by norm_num) (n := k)
  rw [exp_add, exp_add, exp_log (by norm_num : (0:ℝ)<2), exp_nat_mul,
    exp_log (by norm_num : (0:ℝ)<60), two_mul (logInvScale k), exp_add]
  rw [stageScale, exp_neg, div_inv_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hlen (exp_pos (logInvScale k)).le,
    one_le_mul_of_one_le_of_one_le h60 (one_le_mul_of_one_le_of_one_le hd hd)]

/-- Promote variable-scale covers with fixed multiplicative constants to a bound
at every sufficiently small radius. The finer-stage loss uses the explicit
quadratic reciprocal log-scale. -/
theorem powerCover_of_stage_bounds {K : Set X} {D : ℝ} (hD : 0 < D) (A : ℝ)
    (hstage : ∀ k : ℕ, ∃ (N : ℕ) (c : Fin N → X),
      (N : ℝ) ≤ exp (A + (k:ℝ)*log 60 + 2*logInvScale k) ∧
      ∀ x ∈ K, ∃ i, dist x (c i) ≤ D * stageScale k)
    {e : ℝ} (he : 0 < e) : ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r (2+e) := by
  have hlog : Tendsto logInvScale atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)*log 100000)
    · intro k
      unfold logInvScale
      have : 0 ≤ log 2 / 2 * (k : ℝ) * (k+1) := by positivity
      linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 10000)]
    · exact tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num))
  have hconst := (hlog.const_mul_atTop (show 0 < e/2 by linarith)).eventually_ge_atTop
    (A - log 2 + (2+e)*log D - (2+e/2)*log 2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp <|
    (eventually_next_log_bound (show 0 < e/2 by linarith)).and hconst
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (mul_pos hD (stageScale_pos N)))]
    with r hr hsmall
  have hr' : 0 < r := hr
  have hsmall' : r < D*stageScale N := hsmall
  have hb : 2*r/D < 2*stageScale N := (div_lt_iff₀ hD).mpr (by linarith)
  obtain ⟨k,hk,hlo,hhi⟩ := next_stage (div_pos (by positivity) hD) hb
  obtain ⟨n,c,hn,hc⟩ := hstage (k+1)
  have h1 : D*stageScale (k+1) ≤ r := by linarith [(le_div_iff₀ hD).mp hlo]
  have h2 : r ≤ D*stageScale k := by linarith [(div_le_iff₀ hD).mp hhi]
  refine ⟨n,c,hn.trans ?_,fun x hx => (hc x hx).imp fun _ h => h.trans h1⟩
  rw [rpow_def_of_pos hr',Nat.cast_add,Nat.cast_one]
  apply exp_le_exp.mpr
  have hrlog := log_le_log hr' h2
  rw [log_mul hD.ne' (stageScale_pos _).ne',stageScale,log_exp] at hrlog
  obtain ⟨h₁,h₂⟩ := hN k hk
  nlinarith [mul_le_mul_of_nonneg_right hrlog (show 0 ≤ 2+e by linarith)]

/-- From curve lengths, unit-speed parametrizations, and tube inclusion alone,
every sufficiently small radius admits the bound r^{-(2+e)}. -/
theorem tube_powerCover (K : Set X) (L : ℕ → ℝ) (g : ℕ → ℝ → X)
    (h0 : L 0 ≤ 1) (hpos : ∀ k, 0 ≤ L k)
    (hL : ∀ k, L (k+1) ≤ 10 * stageMultiplicity (k+1) * L k)
    (hg : ∀ k, LipschitzOnWith 1 (g k) (Icc 0 (L k)))
    (hK : ∀ k x, x ∈ K → ∃ t ∈ Icc 0 (L k), dist x (g k t) ≤ stageScale k)
    {e : ℝ} (he : 0 < e) : ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r (2+e) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_next_log_bound he)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
    (mul_pos (by norm_num) (stageScale_pos N) : 0 < 2*stageScale N))] with r hr hrN
  obtain ⟨k,hk,hl,hu⟩ := next_stage hr hrN
  obtain ⟨c,hc⟩ := cover_curve_tube K (stageScale_pos (k+1)) (g _) (hg _) (hK _)
  refine ⟨_,c,?_,fun x hx => (hc x hx).imp fun _ h => h.trans hl⟩
  rw [Nat.cast_add, Nat.cast_one]
  apply (stage_count_le h0 hpos hL (k+1)).trans
  rw [Nat.cast_add, Nat.cast_one, rpow_def_of_pos hr]
  apply exp_le_exp.mpr
  have ht := log_le_log hr hu
  rw [log_mul (by norm_num) (stageScale_pos _).ne', stageScale, log_exp] at ht
  nlinarith [hN k hk, mul_le_mul_of_nonneg_right ht (show 0 ≤ 2+e by linarith)]

theorem lowerBoxDim_le_upperBoxDim (K : Set X) : lowerBoxDim K ≤ upperBoxDim K := by
  apply le_iInf
  intro d
  exact iInf_le (fun b : {b : ℝ≥0 // ∃ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r b} =>
    (b.val : ℝ≥0∞)) ⟨d.val,d.property.frequently⟩

theorem dimH_le_lowerBoxDim (K : Set X) : dimH K ≤ lowerBoxDim K := by
  classical
  borelize X
  apply le_iInf
  rintro ⟨d,hd⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  obtain ⟨r,hr,hrc⟩ := exists_seq_forall_of_frequently
    (hd.and_eventually (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0))
  have hp (k) : 0 < r k := (hrc k).2
  choose N c hN hc using fun k => (hrc k).1
  let B (k : ℕ) (i : Fin (N k)) := closedBall (c k i) (r k)
  have hdiam (k i) : ediam (B k i) ≤ ENNReal.ofReal (2*r k) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    exact (dist_triangle_right x y (c k i)).trans
      (by linarith [mem_closedBall.mp hx, mem_closedBall.mp hy])
  have hcov (k) : K ⊆ ⋃ i, B k i := fun x hx =>
    mem_iUnion.mpr (hc k x hx)
  have ht : Tendsto (fun k => ENNReal.ofReal (2*r k)) atTop (𝓝 0) := by
    have ht := (hr.mono_right nhdsWithin_le_nhds).const_mul 2
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hμ := Measure.hausdorffMeasure_le_liminf_sum (d:ℝ) K _ ht B
    (.of_forall hdiam) (.of_forall hcov)
  have hcost (k) : (∑ i, ediam (B k i) ^ (d:ℝ)) ≤ ENNReal.ofReal ((2:ℝ) ^ (d:ℝ)) := by
    have hk := hp k
    calc
      _ ≤ ∑ _i : Fin (N k), ENNReal.ofReal (2*r k) ^ (d:ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam k i) d.coe_nonneg
      _ = ENNReal.ofReal ((N k : ℝ) * (2*r k) ^ (d:ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) d.coe_nonneg,
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (r k) ^ (-(d:ℝ)) * (2*r k) ^ (d:ℝ) :=
            mul_le_mul_of_nonneg_right (hN k) (Real.rpow_nonneg (by positivity) _)
          _ = _ := by
            rw [Real.mul_rpow (by norm_num) (hp k).le, Real.rpow_neg (hp k).le]
            field_simp [(Real.rpow_pos_of_pos (hp k) (d:ℝ)).ne']
  have hlim := liminf_le_liminf (show ∀ᶠ k in atTop, _ ≤ _ from .of_forall hcost)
  rw [liminf_const] at hlim
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ.trans hlim)

/-- Dimension bounds for a set contained in the stage tubes. The only growth
hypothesis concerns axis lengths. All covering estimates are derived above. -/
theorem tube_dimensions_le_two (K : Set X) (L : ℕ → ℝ) (g : ℕ → ℝ → X)
    (h0 : L 0 ≤ 1) (hpos : ∀ k, 0 ≤ L k)
    (hL : ∀ k, L (k+1) ≤ 10 * stageMultiplicity (k+1) * L k)
    (hg : ∀ k, LipschitzOnWith 1 (g k) (Icc 0 (L k)))
    (hK : ∀ k x, x ∈ K → ∃ t ∈ Icc 0 (L k), dist x (g k t) ≤ stageScale k) :
    dimH K ≤ 2 ∧ lowerBoxDim K ≤ 2 ∧ upperBoxDim K ≤ 2 := by
  have hu : upperBoxDim K ≤ 2 := by
    apply ENNReal.le_of_forall_pos_le_add
    intro e he _
    have h := tube_powerCover K L g h0 hpos hL hg hK (e := (e:ℝ)) he
    exact iInf_le (fun d : {d : ℝ≥0 // ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d} => (d.val : ℝ≥0∞))
      ⟨2+e,h⟩
  have hl := (lowerBoxDim_le_upperBoxDim K).trans hu
  exact ⟨(dimH_le_lowerBoxDim K).trans hl,hl,hu⟩

end Shortcut
