/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.AttachmentSet
public import Shortcut.Dimension.AttachmentSetDigits

/-! # Exact Hausdorff dimension of a corner Cantor dust in a finite cube -/

@[expose] public section
noncomputable section
namespace Shortcut.Attachment
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal NNReal

abbrev Address (n : ℕ) := Fin n → Bits
def point {n : ℕ} (r : ℝ) (a : Address n) (i : Fin n) := value r (a i)
def dust (n : ℕ) (r : ℝ) := range (point (n := n) r)

theorem dust_dim_upper (n : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) {e : ℝ≥0}
    (hpow : r ^ (e:ℝ) = 1/2) :
    dimH (dust n r) ≤ ((n*e : ℝ≥0) : ℝ≥0∞) := by
  classical
  let d : ℝ := (n:ℝ)*e
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs : (r:ℝ) ^ d = (1/2 : ℝ)^n := by
    rw [show d = (e:ℝ)*(n:ℝ) by dsimp [d]; ring,Real.rpow_mul_natCast hr.le,hpow]
  let A (k : ℕ) := Fin n → Fin k → Fin 2
  let center (k : ℕ) (b : A k) : Fin n → ℝ := fun i => value r fun j =>
    if h : j < k then b i ⟨j,h⟩ else 0
  let B (k : ℕ) (b : A k) := closedBall (center k b) (r^k)
  have hc (k : ℕ) : dust n r ⊆ ⋃ b : A k, B k b := by
    rintro _ ⟨a,rfl⟩
    refine mem_iUnion.mpr ⟨fun i j => a i j.val,?_⟩
    apply (dist_pi_le_iff (pow_nonneg hr.le k)).mpr
    intro i
    exact value_prefix_le hr.le h1 (fun j hj => by simp [hj])
  have hdiam (k : ℕ) (b : A k) : ediam (B k b) ≤ ENNReal.ofReal (2*r^k) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    exact (dist_triangle_right x y (center k b)).trans (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy])
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (2*r^k)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).const_mul 2
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hμ := Measure.hausdorffMeasure_le_liminf_sum d (dust n r) _ ht B
    (.of_forall hdiam) (.of_forall hc)
  have cost (k : ℕ) : (∑ b : A k, ediam (B k b) ^ d) ≤ ENNReal.ofReal ((2:ℝ)^d) := by
    have heq : (Fintype.card (A k):ℝ) * (2*r^k)^d = (2:ℝ)^d := by
      simp only [A,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hr.le _),← Real.rpow_natCast_mul hr.le,
        mul_comm (k:ℝ) d, Real.rpow_mul_natCast hr.le, hs]
      rw [one_div,inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n k]
      field_simp
    calc
      _ ≤ ∑ _ : A k, ENNReal.ofReal (2*r^k) ^ d := Finset.sum_le_sum fun b _ =>
        ENNReal.rpow_le_rpow (hdiam k b) hd
      _ = ENNReal.ofReal ((Fintype.card (A k):ℝ) * (2*r^k)^d) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hd, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
      _ = _ := congrArg ENNReal.ofReal heq
  have hlim := liminf_le_liminf (show ∀ᶠ k in atTop, _ ≤ _ from .of_forall cost)
  rw [liminf_const] at hlim
  apply dimH_le_of_hausdorffMeasure_ne_top
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ.trans hlim)

theorem dust_dim_lower (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r < 1/2) {e : ℝ≥0}
    (he : 0 < e) (hpow : r ^ (e:ℝ) = 1/2) :
    ((n*e : ℝ≥0) : ℝ≥0∞) ≤ dimH (dust n r) := by
  classical
  let read (x : Fin n → ℝ) (i : Fin n) := ofDigits (Function.invFun (value r) (x i))
  have hread (a : Address n) (i : Fin n) : read (point r a) i = ofDigits (a i) := by
    exact congrArg ofDigits (Function.leftInverse_invFun (value_injective hr hh) (a i))
  let M := (1-2*r)⁻¹ ^ (e:ℝ)
  have hM : 0 ≤ M := Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _
  let C : ℝ≥0 := ⟨M,hM⟩
  have hol : HolderOnWith C e read (dust n r) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    have bound : dist (read (point r a)) (read (point r b)) ≤ M * dist (point r a) (point r b) ^ (e:ℝ) := by
      apply (dist_pi_le_iff (mul_nonneg hM (Real.rpow_nonneg dist_nonneg _))).mpr
      intro i
      rw [hread,hread,Real.dist_eq]
      exact (binary_bound hr hh he hpow (a i) (b i)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (dist_le_pi_dist (point r a) (point r b) i) e.coe_nonneg) hM)
    rw [edist_dist,edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg e.coe_nonneg]
    have hcoe : (C:ℝ≥0∞) = ENNReal.ofReal M := (ENNReal.ofReal_coe_nnreal (p := C)).symm
    rw [hcoe,← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal bound
  have hsur : unitBox n ⊆ read '' (dust n r) := by
    intro x hx
    have hex (i : Fin n) : ∃ a : Bits, ofDigits a = x i := by
      have h := ofDigits_SurjOn (by decide : 1 < 2) (show x i ∈ Icc 0 1 from ⟨hx.1 i,hx.2 i⟩)
      simpa only [image_univ,mem_range] using h
    choose a ha using hex
    exact ⟨point r a,⟨a,rfl⟩,funext fun i => (hread a i).trans (ha i)⟩
  have h := (dimH_mono hsur).trans (hol.dimH_image_le he)
  rw [unitBox_dim,ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast he.ne')) (Or.inl ENNReal.coe_ne_top)] at h
  simpa using h

theorem dust_dim (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r < 1/2) {e : ℝ≥0}
    (he : 0 < e) (hpow : r ^ (e:ℝ) = 1/2) :
    dimH (dust n r) = ((n*e : ℝ≥0) : ℝ≥0∞) :=
  (dust_dim_upper n hr (by linarith) hpow).antisymm (dust_dim_lower n hr hh he hpow)

end Shortcut.Attachment
