/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Embedding
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Compact connected attachments in the left slab -/

@[expose] public section
noncomputable section
namespace Shortcut.Attachment
open Set Metric
open scoped ENNReal NNReal

/-- The first coordinate is at most one twentieth; all coordinates lie in the unit interval. -/
def slab {n : ℕ} (i : Fin n) := {x : Space n | x ∈ cube ∧ x i ≤ 1/20}

def unitBox (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1

theorem unitBox_compact (n : ℕ) : IsCompact (unitBox n) := isCompact_Icc

theorem unitBox_connected (n : ℕ) : IsConnected (unitBox n) :=
  (convex_Icc (𝕜 := ℝ) 0 1).isConnected ⟨0,le_rfl,fun _ => zero_le_one⟩

theorem unitBox_dim (n : ℕ) : dimH (unitBox n) = n := by
  apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin n))
  rw [← Real.dimH_ball_pi_fin (fun _ : Fin n => (1/2:ℝ)) (by norm_num : (0:ℝ)<1/2)]
  apply dimH_mono
  intro x hx
  have bounds (i : Fin n) : |x i - 1/2| < 1/2 := (show _ ≤ dist x (fun _ => (1/2:ℝ)) from
    dist_le_pi_dist x _ i).trans_lt hx
  exact ⟨fun i => by change 0 ≤ x i; linarith [(abs_lt.mp (bounds i)).1],
    fun i => by change x i ≤ 1; linarith [(abs_lt.mp (bounds i)).2]⟩

/-- A model in the sup-norm cube, transferred to the Euclidean norm, shrunk
uniformly, and joined to the specified attachment point by one segment. -/
theorem place {n : ℕ} (i : Fin n) (p : Space n) (hp : p ∈ slab i)
    {S : Set (Fin n → ℝ)} (hc : IsCompact S) (hn : IsConnected S) (h0 : 0 ∈ S)
    (hs : S ⊆ unitBox n) (hd : 1 ≤ dimH S) :
    ∃ A : Set (Space n), IsCompact A ∧ IsConnected A ∧ A ⊆ slab i ∧ p ∈ A ∧ dimH A = dimH S := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let B := (fun x : Space n => (1/20 : ℝ) • x) '' (e '' S)
  have hB0 : (0 : Space n) ∈ B := ⟨0,⟨0,h0,e.map_zero⟩,smul_zero _⟩
  have hBc : IsCompact B := (hc.image e.continuous).image
    (lipschitzWith_smul (1/20:ℝ)).continuous
  have hBn : IsConnected B := (hn.image _ e.continuous.continuousOn).image _
    (lipschitzWith_smul (1/20:ℝ)).continuous.continuousOn
  have hBs : B ⊆ slab i := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h := hs hx
    change (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) at h
    change (∀ j, (1/20 : ℝ)*x j ∈ Icc 0 1) ∧ (1/20 : ℝ)*x i ≤ 1/20
    exact ⟨fun j => ⟨by linarith [h.1 j],by linarith [h.2 j]⟩,by linarith [h.2 i]⟩
  have hBd : dimH B = dimH S := by
    rw [← e.dimH_image S]
    apply le_antisymm ((lipschitzWith_smul (1/20 : ℝ)).dimH_image_le _)
    have hi := (lipschitzWith_smul (20:ℝ)).dimH_image_le B
    simpa [B,image_image,smul_smul] using hi
  let L := segment ℝ (0 : Space n) p
  have hLs : L ⊆ slab i := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    simp only [smul_zero,zero_add]
    have hb' : b ≤ 1 := by linarith
    change (∀ j, b*p j ∈ Icc 0 1) ∧ b*p i ≤ 1/20
    exact ⟨fun j => ⟨mul_nonneg hb (hp.1 j).1,(mul_le_mul_of_nonneg_right hb' (hp.1 j).1).trans
      (by simpa using (hp.1 j).2)⟩,
      (mul_le_mul_of_nonneg_right hb' (hp.1 i).1).trans (by simpa using hp.2)⟩
  have hLd : dimH L ≤ 1 := by
    by_cases h : (0 : Space n) = p
    · simp [L,← h]
    · exact (Real.dimH_segment h).le
  have hLc : IsCompact L := by
    rw [show L = range (Path.segment 0 p) from (Path.range_segment ..).symm]
    exact isCompact_range (Path.segment 0 p).continuous
  refine ⟨B ∪ L,hBc.union hLc,
    hBn.union (by exact ⟨0,hB0,left_mem_segment ..⟩)
      ((convex_segment ..).isConnected ⟨p,right_mem_segment ..⟩),
    union_subset hBs hLs,Or.inr (right_mem_segment ..),?_⟩
  rw [dimH_union,hBd,max_eq_left (hLd.trans hd)]

/-- All integral dimensions between one and the ambient dimension are attained. -/
theorem integer {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (i : Fin n) (p : Space n) (hp : p ∈ slab i) :
    ∃ A : Set (Space n), IsCompact A ∧ IsConnected A ∧ A ⊆ slab i ∧ p ∈ A ∧ dimH A = m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  let e (a : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin a => ℝ)).symm
  let S := (e (m+k)).symm '' (zeroPad k '' (e m '' unitBox m))
  have hc : IsCompact S := (((unitBox_compact _).image (e _).continuous).image
    (zeroPad_isometry m k).continuous).image (e _).symm.continuous
  have hn : IsConnected S := (((unitBox_connected _).image _ (e _).continuous.continuousOn).image _
    (zeroPad_isometry m k).continuous.continuousOn).image _ (e _).symm.continuous.continuousOn
  have h0 : (0 : Fin (m+k) → ℝ) ∈ S := by
    refine ⟨0,⟨0,⟨0,⟨le_rfl,fun _ => zero_le_one⟩,(e m).map_zero⟩,?_⟩,(e _).symm.map_zero⟩
    ext j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;> simp [zeroPad]
  have hs : S ⊆ unitBox _ := by
    rintro _ ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
    have h := zeroPad_cube (k := k) (show e m u ∈ cube from fun j => ⟨hu.1 j,hu.2 j⟩)
    exact ⟨fun j => (h j).1,fun j => (h j).2⟩
  have hd : dimH S = m := by
    rw [show S = _ from rfl,(e _).symm.dimH_image,(zeroPad_isometry m k).dimH_image,(e m).dimH_image,
      unitBox_dim]
  obtain ⟨A,hc,hn,hs,hp,he⟩ := place i p hp hc hn h0 hs (hd ▸ (by exact_mod_cast hm))
  exact ⟨A,hc,hn,hs,hp,he.trans hd⟩

end Shortcut.Attachment
