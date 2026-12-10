/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.StageCharts
public import Shortcut.Dimension.TubeLimit
public import Shortcut.Dimension.StageCaps
public import Shortcut.Dimension.NullShortcut

/-! # All-radii covering numbers for the actual swept-set intersection -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set Metric Real Filter
open scoped unitInterval Topology NNReal ENNReal

private theorem xyz_lip : LipschitzWith 2 xyz := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h : dist (xyz p) (xyz q)^2 = (dist p.1 q.1)^2 + (dist p.2 q.2)^2 := by
    simp [xyz,EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ,Real.dist_eq]
  have ha := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have hb := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  rw [Prod.dist_eq,NNReal.coe_ofNat]
  have hmax : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := dist_nonneg.trans ha
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) hmax)).mp
  rw [h]
  nlinarith [(sq_le_sq₀ dist_nonneg hmax).mpr ha, (sq_le_sq₀ dist_nonneg hmax).mpr hb,
    sq_nonneg (max (dist p.1 q.1) (dist p.2 q.2))]

private def rods (k : ℕ) := 3^k * (stages .varying k).itinerary.count

private theorem rods_bound (k : ℕ) : (rods k : ℝ)*stageScale k ≤ (60:ℝ)^k := by
  apply scaled_length_bound (L := fun j => (rods j : ℝ)) _ _ k
  · norm_num [rods,stages_count]
  · intro j
    have h : 1 ≤ multiplicity .varying j := by
      unfold multiplicity
      exact Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have hstep : rods (j+1) = rods j * (3 * (2 * multiplicity .varying j+1)) := by
      simp only [rods,stages,advance_count,pow_succ]; ring
    rw [hstep,stageMultiplicity_eq]
    push_cast
    have hm : (1:ℝ) ≤ multiplicity .varying j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (rods j)),
      Nat.cast_nonneg (α := ℝ) (rods j)]

private theorem explicit_stage_cover (k : ℕ) :
    ∃ (N : ℕ) (c : Fin N → Space 3),
      (N : ℝ) ≤ exp (log 8 + (k:ℝ)*log 60 + 2*logInvScale k) ∧
      ∀ x ∈ stageTube .varying k, ∃ j, dist x (c j) ≤ (2*Chart.chartBound) * stageScale k := by
  classical
  let s := stageScale k
  have hs : 0 < s := stageScale_pos k
  obtain ⟨N,c,hN,hcov⟩ := Chart.charts_cover (radius_pos .varying k)
    (Chart.stages_charts .varying k) xyz xyz_lip
  refine ⟨N,c,?_,?_⟩
  · rw [← stageScale_eq_radius] at hN
    have hc : (N:ℝ) ≤ 4 * (rods k : ℝ) * ((⌊1/s⌋₊:ℝ)+1) := by
      exact_mod_cast hN.trans_eq (by unfold rods; ring)
    have hm' : (⌊1/s⌋₊:ℝ)+1 ≤ 1/s+1 := by
      linarith [Nat.floor_le (show 0 ≤ 1/s by positivity)]
    apply (hc.trans (mul_le_mul_of_nonneg_left hm' (by positivity))).trans
    have hb := rods_bound k
    have hh : (rods k:ℝ) ≤ (60:ℝ)^k * exp (logInvScale k) := by
      rwa [stageScale,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hb
    have hd : 1 ≤ exp (logInvScale k) := one_le_exp (logInvScale_nonneg k)
    rw [show 1/s = exp (logInvScale k) by simp [s,stageScale,exp_neg]]
    rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<8),exp_nat_mul,
      exp_log (by norm_num : (0:ℝ)<60),two_mul (logInvScale k),exp_add]
    nlinarith [mul_le_mul_of_nonneg_right hh (exp_pos (logInvScale k)).le,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (rods k))]
  · rintro _ ⟨v,hv,t,rfl⟩
    simp only [stagePath,OuterPath,Path.map_coe,Function.comp_apply]
    simpa only [← stageScale_eq_radius,NNReal.coe_ofNat] using
      hcov v hv _ (mem_range_self t)

/-- No a priori covering or length estimates are inputs here. The bound
comes from the number and uniform Lipschitz constants of the actual routed patches. -/
theorem explicit_limit_powerCover {e : ℝ} (he : 0 < e) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover (⋂ k, stageTube .varying k) r (2+e) := by
  apply powerCover_of_stage_bounds (D := 2*Chart.chartBound) _ (log 8) _ he
  · have : (30:ℝ≥0) ≤ Chart.chartBound := le_add_of_nonneg_right (by positivity)
    exact mul_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ≥0)<30) this)
  · intro k
    obtain ⟨N,c,hc,h⟩ := explicit_stage_cover k
    exact ⟨N,c,hc,fun x hx => h x (mem_iInter.mp hx k)⟩

/-- Mathlib's external covering number at all sufficiently small real radii. -/
theorem explicit_limit_coveringNumber {e : ℝ} (he : 0 < e) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, externalCoveringNumber r.toNNReal (⋂ k, stageTube .varying k) ≤
      (⌊r ^ (-(2+e))⌋₊ : ℕ) := by
  filter_upwards [explicit_limit_powerCover he,self_mem_nhdsWithin] with r h hr
  have hr' : 0 < r := hr
  have hcoe : r.toNNReal = (⟨r,hr'.le⟩ : ℝ≥0) := by
    apply Subtype.ext
    change (r.toNNReal : ℝ) = r
    simp [hr'.le]
  rw [hcoe]
  exact h.externalCoveringNumber_le hr'.le

theorem explicit_limit_dimensions_le_two :
    let K := ⋂ k, stageTube .varying k
    dimH K ≤ 2 ∧ lowerBoxDim K ≤ 2 ∧ upperBoxDim K ≤ 2 := by
  let K := ⋂ k, stageTube .varying k
  have hu : upperBoxDim K ≤ 2 := by
    apply ENNReal.le_of_forall_pos_le_add
    intro e he _
    have h := explicit_limit_powerCover (e := (e:ℝ)) he
    exact iInf_le (fun d : {d : ℝ≥0 // ∀ᶠ r : ℝ in 𝓝[>] 0, PowerCover K r d} => (d.val : ℝ≥0∞))
      ⟨2+e,h⟩
  exact ⟨(dimH_le_lowerBoxDim K).trans ((lowerBoxDim_le_upperBoxDim K).trans hu),
    (lowerBoxDim_le_upperBoxDim K).trans hu,hu⟩

/-- Interface to the short-chord obstruction. Once a pair with positive cost
is supplied on the routed limit, the unconditional metric threshold gives the
matching lower bound for all three dimensions. -/
theorem explicit_limit_dimensions_of_shortcut_pos {p q : Space 3}
    (hp : p ∈ ⋂ k, stageTube .varying k) (hq : q ∈ ⋂ k, stageTube .varying k)
    (hcost : 0 < shortcutDist (⋂ k, stageTube .varying k) p q) :
    let K := ⋂ k, stageTube .varying k
    dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2 := by
  borelize (Space 3)
  let K := ⋂ k, stageTube .varying k
  obtain ⟨hc,hn,_⟩ := explicit_nested_limit .varying
  have h := two_le_dimH_of_shortcutDist_pos (hasGeodesics_normed (Space 3)) hc hn hp hq hcost
  obtain ⟨hH,hL,hU⟩ := explicit_limit_dimensions_le_two
  have h' := h.trans (dimH_le_lowerBoxDim K)
  exact ⟨hH.antisymm h,hL.antisymm h',hU.antisymm (h'.trans (lowerBoxDim_le_upperBoxDim K))⟩

end Shortcut.Tube
