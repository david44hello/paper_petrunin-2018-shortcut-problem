/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.AttachmentSetContinuum

/-! # Attachments of every prescribed real Hausdorff dimension -/

@[expose] public section
noncomputable section
namespace Shortcut.Attachment
open Set Real
open scoped NNReal ENNReal

/-- The whole interval of dimensions from one through the ambient dimension
is available at every point of the closed slab. -/
theorem prescribed {n : ℕ} (i : Fin n) (p : Space n) (hp : p ∈ slab i)
    {d : ℝ} (h1 : 1 ≤ d) (hn : d ≤ n) :
    ∃ A : Set (Space n), IsCompact A ∧ IsConnected A ∧ A ⊆ slab i ∧ p ∈ A ∧
      dimH A = ENNReal.ofReal d := by
  have hn0 : 0 < n := i.pos
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  rcases hn.eq_or_lt with heq|hlt
  · obtain ⟨A,hc,hconn,hs,hpA,hD⟩ := integer (m := n) hn0 le_rfl i p hp
    exact ⟨A,hc,hconn,hs,hpA,by simpa [heq] using hD⟩
  let e : ℝ≥0 := ⟨d/n, div_nonneg (by linarith) hnR.le⟩
  have he : 0 < (e:ℝ) := div_pos (by linarith) hnR
  have he1 : (e:ℝ) < 1 := (div_lt_one hnR).mpr hlt
  let r : ℝ := (1/2 : ℝ)^((e:ℝ)⁻¹)
  have hr : 0 < r := rpow_pos_of_pos (by norm_num) _
  have hh : r < 1/2 := rpow_lt_self_of_lt_one (by norm_num) (by norm_num) ((one_lt_inv₀ he).mpr he1)
  have hpow : r^(e:ℝ) = 1/2 := rpow_inv_rpow (by norm_num) he.ne'
  have hdim : ((n*e : ℝ≥0):ℝ) = d := by
    change (n:ℝ)*(d/n) = d
    field_simp
  have hge : 1 ≤ n*e := by
    exact_mod_cast (show (1:ℝ) ≤ ((n*e : ℝ≥0):ℝ) by rwa [hdim])
  have hD := connectedDust_dim n hr hh (he : 0 < e) hpow hge
  have hd' : dimH (connectedDust n r) = ENNReal.ofReal d := by
    rw [hD,← hdim,ENNReal.ofReal_coe_nnreal]
  obtain ⟨A,hc,hconn,hs,hpA,hA⟩ := place i p hp (connectedDust_compact n hr.le (by linarith))
    (connectedDust_connected n hr.le (by linarith)) (zero_mem_connectedDust n r)
    (connectedDust_subset n hr.le (by linarith)) (hD ▸ (by exact_mod_cast hge))
  exact ⟨A,hc,hconn,hs,hpA,hA.trans hd'⟩

/-- Left-face version of the attachment required in Corollary 1.1. -/
theorem leftFace {n : ℕ} (hn : 3 ≤ n) (p : Space n) (hp : p ∈ cube)
    (hp0 : p ⟨0,by omega⟩ = 0) {d : ℝ} (hd : 2 < d) (hdn : d ≤ n) :
    ∃ A : Set (Space n), IsCompact A ∧ IsConnected A ∧ A ⊆ cube ∧
      (∀ x ∈ A, x ⟨0,by omega⟩ ≤ 0.05) ∧ p ∈ A ∧ dimH A = ENNReal.ofReal d := by
  obtain ⟨A,hc,hconn,hs,hpA,hD⟩ := prescribed ⟨0,by omega⟩ p
    (show p ∈ slab ⟨0,by omega⟩ from ⟨hp,by rw [hp0]; norm_num⟩) (by linarith : 1 ≤ d) hdn
  exact ⟨A,hc,hconn,fun x hx => (hs hx).1,fun x hx => (hs hx).2.trans (by norm_num),hpA,hD⟩

/-- Gluing at the specified point preserves compactness and connectedness,
and gives the prescribed dimension whenever the old dimension is at most d. -/
theorem attachTo {n : ℕ} (i : Fin n) {K : Set (Space n)} (hKc : IsCompact K)
    (hKn : IsConnected K) (p : Space n) (hpK : p ∈ K) (hp : p ∈ slab i)
    {d : ℝ} (hd : 1 ≤ d) (hn : d ≤ n) (hKd : dimH K ≤ ENNReal.ofReal d) :
    ∃ A : Set (Space n), IsCompact A ∧ IsConnected A ∧ A ⊆ slab i ∧ p ∈ A ∧
      dimH A = ENNReal.ofReal d ∧ IsCompact (K ∪ A) ∧ IsConnected (K ∪ A) ∧
      dimH (K ∪ A) = ENNReal.ofReal d := by
  obtain ⟨A,hc,hconn,hs,hpA,hD⟩ := prescribed i p hp hd hn
  exact ⟨A,hc,hconn,hs,hpA,hD,hKc.union hc,hKn.union ⟨p,hpK,hpA⟩ hconn,
    by rw [dimH_union,hD,max_eq_right hKd]⟩


end Shortcut.Attachment
