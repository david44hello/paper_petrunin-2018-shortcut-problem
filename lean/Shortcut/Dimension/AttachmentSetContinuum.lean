/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.AttachmentSetDust
import Mathlib.Algebra.BigOperators.Fin

/-! # A compact connected completion of the fractional Cantor dust

All addresses start at the origin. Before time one each branch uses only
finitely many digits and lies in a countable union of segments. At time one
the endpoints realize the whole Cantor dust.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Attachment
open Set Metric Real
open scoped ENNReal NNReal unitInterval

def ramp (j : ℕ) (t : I) : ℝ := max 0 (1 - ((j:ℝ)+1)*(1-t.val))

private theorem ramp_bounds (j : ℕ) (t : I) : 0 ≤ ramp j t ∧ ramp j t ≤ 1 := by
  refine ⟨le_max_left ..,max_le zero_le_one ?_⟩
  have := mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr t.property.2)
  linarith

def branch {n : ℕ} (r : ℝ) (a : Address n) (t : I) (i : Fin n) :=
  ∑' j, term r (a i) j * ramp j t

def connectedDust (n : ℕ) (r : ℝ) := range (fun z : Address n × I => branch r z.1 z.2)

private theorem branch_zero {n : ℕ} (r : ℝ) (a : Address n) : branch r a 0 = 0 := by
  funext i
  have h (j : ℕ) : ramp j 0 = 0 := by
    simp [ramp]
  simp [branch,h]

private theorem branch_one {n : ℕ} (r : ℝ) (a : Address n) : branch r a 1 = point r a := by
  funext i
  simp [branch,point,value,ramp]

private theorem branch_cont {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Continuous (fun z : Address n × I => branch r z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_tsum (u := weight r) (f := fun j (z : Address n × I) => term r (z.1 i) j * ramp j z.2)
  · intro j
    have hb : Continuous (fun z : Address n × I => bit (z.1 i j)) :=
      (continuous_of_discreteTopology : Continuous bit).comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    have ht : Continuous (fun z : Address n × I => ramp j z.2) := by unfold ramp; fun_prop
    exact (continuous_const.mul hb).mul ht
  · exact weight_summable hr h1
  · intro j z
    have ht := term_bounds hr h1 (z.1 i) j
    have hw := ramp_bounds j z.2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hw.1)]
    exact (mul_le_of_le_one_right ht.1 hw.2).trans ht.2

theorem connectedDust_compact (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    IsCompact (connectedDust n r) := isCompact_range (branch_cont hr h1)

theorem zero_mem_connectedDust (n : ℕ) (r : ℝ) : 0 ∈ connectedDust n r :=
  ⟨(fun _ _ => 0,0),branch_zero ..⟩

theorem connectedDust_connected (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    IsConnected (connectedDust n r) := by
  refine ⟨⟨0,zero_mem_connectedDust ..⟩,isPreconnected_of_forall 0 ?_⟩
  rintro _ ⟨⟨a,t⟩,rfl⟩
  exact ⟨range (branch r a),fun _ ⟨u,hu⟩ => ⟨(a,u),hu⟩,⟨0,branch_zero ..⟩,⟨t,rfl⟩,
    isPreconnected_range ((branch_cont (n:=n) hr h1).comp (continuous_const.prodMk continuous_id))⟩

theorem connectedDust_subset (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    connectedDust n r ⊆ unitBox n := by
  rintro _ ⟨⟨a,t⟩,rfl⟩
  have bounds (i : Fin n) (j : ℕ) : 0 ≤ term r (a i) j * ramp j t ∧
      term r (a i) j * ramp j t ≤ weight r j := by
    have ht := term_bounds hr h1 (a i) j
    have hw := ramp_bounds j t
    exact ⟨mul_nonneg ht.1 hw.1,(mul_le_of_le_one_right ht.1 hw.2).trans ht.2⟩
  refine ⟨fun i => tsum_nonneg fun j => (bounds i j).1, fun i => ?_⟩
  have hs := Summable.of_nonneg_of_le (fun j => (bounds i j).1) (fun j => (bounds i j).2)
    (weight_summable hr h1)
  exact (hs.tsum_mono (weight_summable hr h1) (fun j => (bounds i j).2)).trans_eq (weight_sum hr h1)

private abbrev Prefix (n : ℕ) := Σ N : ℕ, Fin n → Fin N → Fin 2

private def endpoint {n : ℕ} (r : ℝ) (b : Prefix n) (t : ℝ) (i : Fin n) :=
  ∑ j : Fin b.1, weight r j * bit (b.2 i j) * (1-((j.val:ℝ)+1)*(1-t))

private def edge {n : ℕ} (r : ℝ) (b : Prefix n) := segment ℝ (endpoint r b 0) (endpoint r b 1)

private theorem before_one {n : ℕ} (r : ℝ) (a : Address n) (t : I) (ht : t.val < 1) :
    ∃ b : Prefix n, branch r a t ∈ edge r b := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge (1/(1-t.val))
  have hp : 0 < 1-t.val := sub_pos.mpr ht
  have hcut (j : ℕ) (hj : N ≤ j) : ramp j t = 0 := by
    apply max_eq_left
    have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
    linarith [(div_le_iff₀ hp).mp hN, mul_le_mul_of_nonneg_right hj' hp.le]
  let b : Prefix n := ⟨N,fun i j => if 0 < 1-((j.val:ℝ)+1)*(1-t.val) then a i j else 0⟩
  refine ⟨b,1-t.val,t.val,sub_nonneg.mpr t.property.2,t.property.1,by ring,?_⟩
  funext i
  change (1-t.val)*endpoint r b 0 i + t.val * endpoint r b 1 i = ∑' j, term r (a i) j * ramp j t
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by rw [hcut j (by simpa using hj),mul_zero]),
    ← Fin.sum_univ_eq_sum_range]
  unfold endpoint
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hc : 0 < 1-((j.val:ℝ)+1)*(1-t.val)
  · simp only [b,ite_eq_left hc,term,ramp,max_eq_right hc.le]
    ring
  · simp [b,hc,term,ramp,max_eq_left (le_of_not_gt hc),bit]

private theorem connectedDust_cover (n : ℕ) (r : ℝ) :
    connectedDust n r ⊆ dust n r ∪ ⋃ b : Prefix n, edge r b := by
  rintro _ ⟨⟨a,t⟩,rfl⟩
  rcases t.property.2.eq_or_lt with h|h
  · left
    have ht : t = 1 := Subtype.ext h
    exact ⟨a,ht ▸ (branch_one r a).symm⟩
  · exact Or.inr (mem_iUnion.mpr (before_one r a t h))

theorem connectedDust_dim (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r < 1/2) {e : ℝ≥0}
    (he : 0 < e) (hpow : r ^ (e:ℝ) = 1/2) (hd : 1 ≤ n*e) :
    dimH (connectedDust n r) = ((n*e : ℝ≥0) : ℝ≥0∞) := by
  have hD := dust_dim n hr hh he hpow
  refine le_antisymm ((dimH_mono (connectedDust_cover n r)).trans ?_) ?_
  · rw [dimH_union,dimH_iUnion]
    apply max_le hD.le
    apply iSup_le
    intro b
    have hle : dimH (edge r b) ≤ 1 := by
      rcases eq_or_ne (endpoint r b 0) (endpoint r b 1) with h|h
      · simp [edge,h]
      · exact (Real.dimH_segment h).le
    exact hle.trans (by exact_mod_cast hd)
  · rw [← hD]
    apply dimH_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨(a,1),branch_one ..⟩

end Shortcut.Attachment
