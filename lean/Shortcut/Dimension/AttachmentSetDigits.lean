/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two separated real-ratio digits and their binary decoder -/

@[expose] public section
noncomputable section
namespace Shortcut.Attachment
open Set Filter Real
open scoped Topology

abbrev Bits := ℕ → Fin 2

def bit (i : Fin 2) : ℝ := i.val
theorem bit_nonneg (i : Fin 2) : 0 ≤ bit i := Nat.cast_nonneg _
theorem bit_le_one (i : Fin 2) : bit i ≤ 1 := by
  unfold bit
  exact_mod_cast (show i.val ≤ 1 by omega)

def weight (r : ℝ) (j : ℕ) := (1-r)*r^j
def term (r : ℝ) (a : Bits) (j : ℕ) := weight r j * bit (a j)
def value (r : ℝ) (a : Bits) := ∑' j, term r a j

theorem weight_nonneg {r : ℝ} (h : 0 ≤ r) (h' : r < 1) (j) : 0 ≤ weight r j :=
  mul_nonneg (by linarith) (pow_nonneg h _)

theorem weight_summable {r : ℝ} (h : 0 ≤ r) (h' : r < 1) : Summable (weight r) :=
  (summable_geometric_of_lt_one h h').mul_left _

theorem weight_sum {r : ℝ} (h : 0 ≤ r) (h' : r < 1) : ∑' j, weight r j = 1 := by
  simp only [weight,tsum_mul_left,tsum_geometric_of_lt_one h h']
  exact mul_inv_cancel₀ (by linarith)

theorem term_bounds {r : ℝ} (h : 0 ≤ r) (h' : r < 1) (a : Bits) (j) :
    0 ≤ term r a j ∧ term r a j ≤ weight r j :=
  ⟨mul_nonneg (weight_nonneg h h' j) (bit_nonneg _),
    mul_le_of_le_one_right (weight_nonneg h h' j) (bit_le_one _)⟩

theorem term_summable {r : ℝ} (h : 0 ≤ r) (h' : r < 1) (a : Bits) :
    Summable (term r a) := Summable.of_nonneg_of_le
      (fun j => (term_bounds h h' a j).1) (fun j => (term_bounds h h' a j).2) (weight_summable h h')

theorem value_mem {r : ℝ} (h : 0 ≤ r) (h' : r < 1) (a : Bits) : value r a ∈ Icc 0 1 :=
  ⟨tsum_nonneg fun j => (term_bounds h h' a j).1,
    ((term_summable h h' a).tsum_mono (weight_summable h h') (fun j => (term_bounds h h' a j).2)).trans_eq
      (weight_sum h h')⟩

theorem value_continuous {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) : Continuous (value r) := by
  refine continuous_tsum (f := fun j (a : Bits) => term r a j) ?_ (weight_summable hr h1) ?_
  · intro j
    exact continuous_const.mul ((continuous_of_discreteTopology : Continuous bit).comp
      (continuous_apply j : Continuous (fun a : Bits => a j)))
  · intro j a
    simpa [Real.norm_eq_abs,abs_of_nonneg (term_bounds hr h1 a j).1] using (term_bounds hr h1 a j).2

theorem value_split {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (a : Bits) (k : ℕ) :
    value r a = (∑ j ∈ Finset.range k, term r a j) + r^k * value r (fun j => a (j+k)) := by
  unfold value
  rw [← (term_summable hr h1 a).sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  simp [term,weight,pow_add]; ring

private theorem value_head {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (a : Bits) :
    value r a = (1-r)*bit (a 0) + r * value r (fun j => a (j+1)) := by
  simpa [term,weight] using value_split hr h1 a 1

theorem value_prefix_dist {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) {a b : Bits} {k : ℕ}
    (h : ∀ j < k, a j = b j) :
    |value r a - value r b| = r^k * |value r (fun j => a (j+k)) - value r (fun j => b (j+k))| := by
  have hs : ∑ j ∈ Finset.range k, term r a j = ∑ j ∈ Finset.range k, term r b j :=
    Finset.sum_congr rfl fun j hj => by rw [term,term,h j (Finset.mem_range.mp hj)]
  rw [value_split hr h1 a k, value_split hr h1 b k, hs, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg (pow_nonneg hr _)]

theorem value_prefix_le {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) {a b : Bits} {k : ℕ}
    (h : ∀ j < k, a j = b j) : |value r a - value r b| ≤ r^k := by
  rw [value_prefix_dist hr h1 h]
  apply mul_le_of_le_one_right (pow_nonneg hr _)
  have hA := value_mem hr h1 (fun j => a (j+k))
  have hB := value_mem hr h1 (fun j => b (j+k))
  apply abs_le.mpr
  constructor <;> linarith [hA.1,hA.2,hB.1,hB.2]

/-- At their first differing digit the two closed cylinders leave a gap
of length (1 − 2r) times the parent scale. -/
theorem value_prefix_gap {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) {a b : Bits} {k : ℕ}
    (h : ∀ j < k, a j = b j) (hk : a k ≠ b k) :
    (1-2*r)*r^k ≤ |value r a - value r b| := by
  rw [value_prefix_dist hr h1 h, mul_comm (1-2*r)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  rw [value_head hr h1 (fun j => a (j+k)),value_head hr h1 (fun j => b (j+k))]
  simp only [Nat.zero_add]
  have digitGap {i j : Fin 2} (hh : i ≠ j) : bit i = 0 ∧ bit j = 1 ∨ bit i = 1 ∧ bit j = 0 := by
    have hne : i.val ≠ j.val := fun he => hh (Fin.ext he)
    unfold bit
    rcases (show i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 by omega) with h|h <;> simp [h]
  have hA := value_mem hr h1 (fun j => a (j+1+k))
  have hB := value_mem hr h1 (fun j => b (j+1+k))
  rcases digitGap hk with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left hA.2 hr,mul_nonneg hr hB.1]
  · rw [ha,hb]
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg hr hA.1,mul_le_mul_of_nonneg_left hB.2 hr]

theorem first_bit_diff {a b : Bits} (h : a ≠ b) : ∃ k, (∀ j < k, a j = b j) ∧ a k ≠ b k := by
  classical
  have hd : ∃ i, a i ≠ b i := Function.ne_iff.mp h
  exact ⟨Nat.find hd,fun j hj => not_not.mp (Nat.find_min hd hj),Nat.find_spec hd⟩

theorem value_injective {r : ℝ} (hr : 0 < r) (hhalf : r < 1/2) : Function.Injective (value r) := by
  intro a b he
  by_contra hab
  obtain ⟨k,h,hk⟩ := first_bit_diff hab
  have hgap := value_prefix_gap hr.le (by linarith) h hk
  rw [he,sub_self,abs_zero] at hgap
  exact (not_lt_of_ge hgap) (mul_pos (by linarith) (pow_pos hr k))

/-- Decoding the two symbols as ordinary binary digits gives a Hölder map. -/
theorem binary_bound {r e : ℝ} (hr : 0 < r) (hh : r < 1/2) (he : 0 < e)
    (hpow : r ^ e = 1/2) (a b : Bits) :
    |ofDigits a - ofDigits b| ≤ (1-2*r)⁻¹ ^ e * |value r a - value r b| ^ e := by
  by_cases hab : a = b
  · simp [hab,he.ne']
  obtain ⟨k,h,hk⟩ := first_bit_diff hab
  have hgap := value_prefix_gap hr.le (by linarith) h hk
  have hc : 0 < 1-2*r := by linarith
  have hs : r^k ≤ (1-2*r)⁻¹ * |value r a - value r b| := by
    rw [← div_eq_inv_mul,le_div_iff₀ hc]
    simpa only [mul_comm] using hgap
  have hb := abs_ofDigits_sub_ofDigits_le h
  calc
    _ ≤ ((2:ℝ)^k)⁻¹ := by simpa using hb
    _ = (r^k)^e := by rw [← Real.rpow_natCast_mul hr.le, mul_comm,Real.rpow_mul_natCast hr.le,hpow,one_div,inv_pow]
    _ ≤ _ := (Real.rpow_le_rpow (pow_nonneg hr.le _) hs he.le).trans_eq
      (Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg _))

end Shortcut.Attachment
