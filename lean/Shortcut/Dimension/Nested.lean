/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
import Mathlib.Topology.Separation.Regular

/-! # Compact connected nested limits and closed face contacts -/

@[expose] public section
namespace Shortcut
open Set

variable {X : Type*} [MetricSpace X] {T : ℕ → Set X}

/-- Contacts with a closed face persist even if the contact points move with the stage. -/
theorem nested_meets_closed (hT : ∀ k, IsCompact (T k)) (hn : ∀ k, T (k+1) ⊆ T k)
    {F : Set X} (hF : IsClosed F) (hmeet : ∀ k, (T k ∩ F).Nonempty) :
    ((⋂ k, T k) ∩ F).Nonempty := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => T k ∩ F) (fun k => inter_subset_inter_left _ (hn k)) hmeet
    ((hT 0).inter_right hF) (fun k => (hT k).isClosed.inter hF)
  have h := mem_iInter.mp hx
  exact ⟨x, mem_iInter.mpr fun k => (h k).1, (h 0).2⟩

theorem nested_stage_subset_open (hT : ∀ k, IsCompact (T k)) (hn : ∀ k, T (k+1) ⊆ T k)
    {U : Set X} (hU : IsOpen U) (h : (⋂ k, T k) ⊆ U) : ∃ k, T k ⊆ U := by
  by_contra! hc
  have hmeet (k) : (T k ∩ Uᶜ).Nonempty := by
    obtain ⟨x,hx,hu⟩ := Set.not_subset.mp (hc k)
    exact ⟨x,hx,hu⟩
  obtain ⟨x,hx,hu⟩ := nested_meets_closed hT hn hU.isClosed_compl hmeet
  exact hu (h hx)

/-- A decreasing sequence of compact connected stages has compact connected intersection. -/
theorem nested_continuum (hT : ∀ k, IsCompact (T k)) (hn : ∀ k, T (k+1) ⊆ T k)
    (hc : ∀ k, IsConnected (T k)) : IsCompact (⋂ k, T k) ∧ IsConnected (⋂ k, T k) := by
  have hcl := isClosed_iInter fun k => (hT k).isClosed
  refine ⟨(hT 0).of_isClosed_subset hcl (iInter_subset _ 0), ?_, ?_⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hn
      (fun k => (hc k).1) (hT 0) (fun k => (hT k).isClosed)
  · apply (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).mpr
    intro a b ha hb hab hdis
    obtain ⟨u,v,hu,hv,hau,hbv,huv⟩ := normal_separation ha hb hdis
    obtain ⟨k,hk⟩ := nested_stage_subset_open hT hn (hu.union hv)
      (hab.trans (union_subset_union hau hbv))
    rcases isPreconnected_iff_subset_of_disjoint.mp (hc k).2 u v hu hv hk
      (by rw [huv.inter_eq, inter_empty]) with h | h
    · left
      intro x hx
      exact (hab hx).resolve_right (fun hb => Set.disjoint_left.mp huv (h (iInter_subset T k hx)) (hbv hb))
    · right
      intro x hx
      exact (hab hx).resolve_left (fun ha => Set.disjoint_left.mp huv (hau ha) (h (iInter_subset T k hx)))

/-- The limiting continuum lies in the cube and meets both specified faces. -/
theorem nested_cube_faces {n : ℕ} (i : Fin n) (T : ℕ → Set (Space n))
    (hT : ∀ k, IsCompact (T k)) (hn : ∀ k, T (k+1) ⊆ T k)
    (hc : ∀ k, IsConnected (T k)) (h0 : T 0 ⊆ cube)
    (hl : ∀ k, ∃ x ∈ T k, x i = 0) (hr : ∀ k, ∃ x ∈ T k, x i = 1) :
    let K := ⋂ k, T k
    IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧ ∃ p ∈ K, ∃ q ∈ K, p i = 0 ∧ q i = 1 := by
  obtain ⟨hK, hcK⟩ := nested_continuum hT hn hc
  have face (a : ℝ) : IsClosed {x : Space n | x i = a} :=
    isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const
  obtain ⟨p,hp,hpl⟩ := nested_meets_closed hT hn (face 0) hl
  obtain ⟨q,hq,hqr⟩ := nested_meets_closed hT hn (face 1) hr
  exact ⟨hK,hcK,(iInter_subset T 0).trans h0,p,hp,q,hq,hpl,hqr⟩

end Shortcut
