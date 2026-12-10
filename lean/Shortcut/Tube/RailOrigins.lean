/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedVisits
import all Shortcut.Tube.Construction

/-! # The parent interval and inherited endpoint labels of each child rod -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set

/-- Trimming the entry and exit of a block trims its first and last rods,
and retains the ports of every occurrence. -/
private theorem inner_trim {A B : Port} (l : Inner A B) {X Y x y : ℝ}
    (hx : X ≤ x) (hy : y ≤ Y) {r : Rail} (hr : r ∈ innerRails l x y) :
    ∃ p ∈ innerRails l X Y, p.port = r.port ∧ p.lo ≤ r.lo ∧ r.hi ≤ p.hi := by
  induction l generalizing X Y x y with
  | one t =>
    cases t
    simp only [innerRails,List.mem_singleton] at hr ⊢
    subst r
    exact ⟨_,rfl,rfl,hx,hy⟩
  | three a R m L b ha hm hb =>
    simp only [innerRails,List.mem_append,List.mem_reverse] at hr ⊢
    rcases hr with (h|h)|h
    · obtain ⟨p,hp,hp'⟩ := ha hx (le_refl R.station) h
      exact ⟨p,Or.inl (Or.inl hp),hp'⟩
    · exact ⟨r,Or.inl (Or.inr h),rfl,le_rfl,le_rfl⟩
    · obtain ⟨p,hp,hp'⟩ := hb (le_refl L.station) hy h
      exact ⟨p,Or.inr hp,hp'⟩

private theorem inner_clear {A B : Port} (l : Inner A B) (g : Regime) (k : ℕ) (hl : innerSafe g k l)
    {x y : ℝ} (hx : x ≤ c (k+1)-9*radius g (k+1)) (hy : d (k+1)+9*radius g (k+1) ≤ y)
    {r : Rail} (hr : r ∈ innerRails l x y) :
    r.lo ≤ c (k+1)-9*radius g (k+1) ∧ d (k+1)+9*radius g (k+1) ≤ r.hi := by
  obtain ⟨_,_,hc,hd⟩ := margins g k
  induction l generalizing x y with
  | one t =>
    cases t
    simp only [innerRails,List.mem_singleton] at hr
    subst r; exact ⟨hx,hy⟩
  | three a R m L b ha hm hb =>
    obtain ⟨h1,hR,h2,hL,h3⟩ := hl
    simp only [innerRails,List.mem_append,List.mem_reverse] at hr
    rcases hr with (h|h)|h
    · exact ha h1 hx (hd.trans hR) h
    · exact hm h2 (hL.trans hc) (hd.trans hR) h
    · exact hb h3 (hL.trans hc) hy h

private def Inherits (g : Regime) (k i : ℕ) (p r : Rail) : Prop :=
  ChildRail g k i p.port r ∧ p.lo ≤ r.lo ∧ r.hi ≤ p.hi ∧
    p.lo ≤ c (k+1)-9*radius g (k+1) ∧ d (k+1)+9*radius g (k+1) ≤ p.hi

private theorem one_pass_parent {A B : Port} (l : Inner A B) (g : Regime) (k i : ℕ)
    (hl : innerSafe g k l) {X Y x y : ℝ} (hx : X ≤ x) (hy : y ≤ Y)
    (hL : x ≤ c (k+1)-9*radius g (k+1)) (hR : d (k+1)+9*radius g (k+1) ≤ y)
    {r : Rail} (hr : r ∈ innerRails (innerPass g k i l) x y) :
    ∃ p ∈ innerRails l X Y, Inherits g k i p r := by
  obtain ⟨q,hq,hc⟩ := innerRails_pass g k i l x y r hr
  obtain ⟨p,hp,he,hlo,hhi⟩ := inner_trim l hx hy hq
  obtain ⟨h₁,h₂⟩ := inner_clear l g k hl hL hR hq
  have hs := radius_pos g (k+1)
  refine ⟨p,hp,?_,?_,?_,hlo.trans h₁,h₂.trans hhi⟩
  · rw [he]
    rcases hc with ⟨h,_,b⟩|h|⟨h,a,_⟩
    · exact Or.inl ⟨h,b⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h,a⟩)
  · rcases hc with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> linarith
  · rcases hc with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩ <;> linarith

private theorem snake_parent {A B : Port} (l : Inner A B) (g : Regime) (k m j : ℕ)
    (hl : innerSafe g k l) {X Y x y : ℝ}
    (hX : X ≤ a (k+1)-9*radius g (k+1)) (hY : b (k+1)+9*radius g (k+1) ≤ Y)
    (hx : X ≤ x) (hy : y ≤ Y) (hL : x ≤ c (k+1)-9*radius g (k+1))
    (hR : d (k+1)+9*radius g (k+1) ≤ y) {r : Rail} (hr : r ∈ outerRails (snakePass g k l m j) x y) :
    ∃ i, j ≤ i ∧ i ≤ j+2*m ∧ ∃ p ∈ innerRails l X Y, Inherits g k i p r := by
  have hs := radius_pos g (k+1)
  obtain ⟨_,hac,_,hdb,_⟩ := layout g k
  induction m generalizing j x y with
  | zero => exact ⟨j,le_rfl,le_rfl,one_pass_parent l g k j hl hx hy hL hR hr⟩
  | succ m ih =>
    simp only [snakePass,outerRails,List.mem_append,List.mem_reverse,roundBend,one_mul,
      neg_mul,sub_neg_eq_add] at hr
    have h₁ : X ≤ a (k+1)+4*radius g (k+1) := by linarith
    have h₂ : d (k+1)+9*radius g (k+1) ≤ b (k+1)-4*radius g (k+1) := by linarith
    have h₃ : b (k+1)-4*radius g (k+1) ≤ Y := by linarith
    have h₄ : a (k+1)+4*radius g (k+1) ≤ c (k+1)-9*radius g (k+1) := by linarith
    rcases hr with (h|h)|h
    · exact ⟨j,le_rfl,by omega,one_pass_parent l g k j hl hx h₃ hL h₂ h⟩
    · exact ⟨j+1,by omega,by omega,one_pass_parent l g k (j+1) hl h₁ h₃ h₄ h₂ h⟩
    · obtain ⟨i,hi,hi',p,hp,hp'⟩ := ih _ h₁ hy h₄ hR h
      exact ⟨i,by omega,by omega,p,hp,hp'⟩

/-- The parent rod contains the entire child longitudinal interval. If the
child reaches an old turn's station at either end, its transverse label is
forced to be the inherited endpoint label on that side. -/
theorem stage_rail_parent_interval (g : Regime) (k : ℕ) {r : Rail}
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) :
    ∃ j, j ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails (stages g k).itinerary 0 1,
      ChildRail g k j p.port r ∧ p.lo ≤ r.lo ∧ r.hi ≤ p.hi ∧
      (r.lo = p.lo → r.port = p.port.comp (label g k j (-10))) ∧
      (r.hi = p.hi → r.port = p.port.comp (label g k j 10)) := by
  have aux {A B : Port} (t : Outer A B)
      (ht : t.Check (innerSafe g k) (· ≤ a k+4*radius g k) (b k-4*radius g k ≤ ·))
      {x y : ℝ} (hx : x ≤ a (k+1)-9*radius g (k+1)) (hy : b (k+1)+9*radius g (k+1) ≤ y)
      (hm : r ∈ outerRails (t.subst _ _ (fun l ↦ snakePass g k l (multiplicity g k) 0)) x y) :
      ∃ j, j ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails t x y, Inherits g k j p r := by
    obtain ⟨ha,hb,_,_⟩ := margins g k
    induction t generalizing x y with
    | one l =>
      obtain ⟨_,hac,_,hdb,_⟩ := layout g k
      have := radius_pos g (k+1)
      obtain ⟨i,_,hi,p,hp,he⟩ := snake_parent l g k _ 0 ht hx hy le_rfl le_rfl
        (by linarith) (by linarith) hm
      exact ⟨i,by omega,p,hp,he⟩
    | three l R m L b h₁ h₂ h₃ =>
      obtain ⟨hl,hR,hm',hL,hb'⟩ := ht
      simp only [Sweep.subst,outerRails,List.mem_append,List.mem_reverse] at hm
      simp only [outerRails,List.mem_append,List.mem_reverse]
      rcases hm with (h|h)|h
      · obtain ⟨i,hi,p,hp,e⟩ := h₁ hl hx (hb.trans hR) h
        exact ⟨i,hi,p,Or.inl (Or.inl hp),e⟩
      · obtain ⟨i,hi,p,hp,e⟩ := h₂ hm' (hL.trans ha) (hb.trans hR) h
        exact ⟨i,hi,p,Or.inl (Or.inr hp),e⟩
      · obtain ⟨i,hi,p,hp,e⟩ := h₃ hb' (hL.trans ha) hy h
        exact ⟨i,hi,p,Or.inr hp,e⟩
  obtain ⟨hx,_,_,_,hy⟩ := layout g k
  obtain ⟨i,hi,p,hp,hc,hl,hh,hL,hR⟩ := aux _ (stages_safe g k) hx hy hr
  have hs := radius_pos g (k+1)
  refine ⟨i,hi,p,hp,hc,hl,hh,?_,?_⟩
  · intro he
    rcases hc with ⟨h,_⟩|⟨_,h,_⟩|⟨_,h⟩
    · exact h
    · exfalso; linarith
    · exfalso; linarith
  · intro he
    rcases hc with ⟨_,h⟩|⟨_,_,h⟩|⟨h,_⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact h

end Shortcut.Tube
