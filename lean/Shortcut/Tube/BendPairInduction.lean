/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.FreshContact

/-! # The complete bend/bend wide-injectivity step of the stage induction -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

private inductive StepBend (g : Regime) (k : ℕ) : Primitive → Prop
  | inherited {A B} (e : Bend A B) (old : Seen (stagePieces g k) (.bend e))
      (i : ℕ) (hi : i ≤ 2*multiplicity g k) (off : ℝ) (ho : |off| ≤ 10) :
      StepBend g k (.bend (e.pull (label g k i off)))
  | fresh (S : FreshSite g k) : StepBend g k (.bend S.bend)

private theorem seenPort {g k} {P : Port} (old : SeenRod (stagePieces g k) P) :
    P ∈ windowPorts g k := by
  obtain ⟨x,y,a,ha⟩ := old
  exact Multiset.mem_bind.mpr ⟨_,ha,Multiset.mem_singleton_self _⟩

private theorem step_bend_kind {g k p} (h : TurnStep g k (stagePieces g k) p) : StepBend g k p := by
  cases h with
  | pullInner e he i hi right =>
    exact .inherited e he i hi _ (by cases right <;> norm_num)
  | pullOuter e he right =>
    cases right
    · exact .inherited e he 0 (by omega) _ (by norm_num)
    · exact .inherited e he _ (by rw [lastIndex_eq]; omega) _ (by norm_num)
  | innerRight P old j hj =>
    exact .fresh ⟨P,seenPort old,.innerRight,j,hj,⟨(by intro he; cases he),(by intro he; cases he)⟩⟩
  | innerLeft P old j hj =>
    exact .fresh ⟨P,seenPort old,.innerLeft,j,hj,⟨(by intro he; cases he),(by intro he; cases he)⟩⟩
  | outerRight P old j hj even =>
    exact .fresh ⟨P,seenPort old,.outerRight,j,hj,⟨(by intro he; cases he),fun _ => even⟩⟩
  | outerLeft P old j hj odd =>
    exact .fresh ⟨P,seenPort old,.outerLeft,j,hj,⟨fun _ => odd,(by intro he; cases he)⟩⟩

private theorem fresh_vs_inherited {g k} (S : FreshSite g k) {A B} {e : Bend A B}
    (he : Seen (stagePieces g k) (.bend e)) (i : ℕ) (hi : i ≤ 2*multiplicity g k) (off : ℝ) (ho : |off| ≤ 10)
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    {s t : I} (hit : xyz (S.bend.run v s) = xyz ((e.pull (label g k i off)).run w t)) : False := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨O⟩ := stage_piece_bend_origin g k hc
  have gap := fresh_pull_slab_gap S.tag rfl O.tag (label g k i off)
    (fun z hz => (inherited_label_fits g k i hi off ho z (by linarith)).trans (by linarith [radius_pos g k]))
    (v:=v) (w:=w) (by linarith) (by linarith) s t
  rw [hit,dist_self] at gap
  linarith [radius_pos g (k+1)]

private theorem same_bend_occurrence {g k} {a b : Placement} {A B} {e : Bend A B}
    (ha : (a,.bend e) ∈ stagePieces g k) (hb : (b,.bend e) ∈ stagePieces g k)
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g k) (hw : ‖w‖ ≤ 7/2*radius g k)
    {s t : I} (hit : stagePath g k v (a.time s)=stagePath g k w (b.time t)) :
    a.time s=b.time t ∧ v=w := by
  have h := hit
  rw [stagePieces_run g k ha,stagePieces_run g k hb] at h
  obtain ⟨O⟩ := stage_piece_bend_origin g k ha
  have e' := O.injective (x₁:=(s,v)) (x₂:=(t,w))
    ⟨trivial,by simpa using (show ‖v‖ ≤ 7*radius g k/2 by linarith)⟩
    ⟨trivial,by simpa using (show ‖w‖ ≤ 7*radius g k/2 by linarith)⟩ (xyz_injective h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
  have ends (i : I) (hi : i=0 ∨ i=1) : a.time i=b.time i := by
    apply (same_time_on_rods g k (stage_endpoint_on_rod g k ha hi)
      (stage_endpoint_on_rod g k hb hi) hv hv ?_).1
    rw [stagePieces_run g k ha,stagePieces_run g k hb]
  have eqp := windows_eq_of_ends g k ha hb (ends 0 (.inl rfl)) (ends 1 (.inr rfl))
  have eqab : a=b := congrArg Prod.fst eqp
  exact ⟨eqab ▸ rfl,rfl⟩

private theorem split_bend_collision (g : Regime) (k : ℕ)
    (par : ∀ (v w : Space 2) (s t : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {a b : Placement} {p q : Primitive} (kp : StepBend g k p) (kq : StepBend g k q)
    (ha : (a,p) ∈ stagePieces g (k+1)) (hb : (b,q) ∈ stagePieces g (k+1))
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    {s t : I} (hit : stagePath g (k+1) v (a.time s)=stagePath g (k+1) w (b.time t)) :
    a.time s=b.time t ∧ v=w := by
  have raw := hit
  rw [stagePieces_run g (k+1) ha, stagePieces_run g (k+1) hb] at raw
  cases kp with
  | inherited e ep i hi u hu =>
    cases kq with
    | inherited f fp j hj z hz =>
      obtain ⟨c,hc⟩ := ep
      obtain ⟨d,hd⟩ := fp
      exact inherited_bend_collision g k par hc hd hi hj hu hz ha hb hv hw hit
    | fresh T => exact (fresh_vs_inherited T ep i hi u hu hw hv raw.symm).elim
  | fresh S =>
    cases kq with
    | inherited f fp j hj z hz => exact (fresh_vs_inherited S fp j hj z hz hv hw raw).elim
    | fresh T =>
      have eqST := S.eq_of_collision T hv hw (xyz_injective raw)
      subst T
      exact same_bend_occurrence ha hb hv hw hit

/-- All pairs of actual bend windows at stage k+1, with no compatibility,
incidence, phase or common-template hypothesis. The induction input concerns
only the usual radius of the parent. The child result holds through 7R/2. -/
theorem bend_bend_wide_step (g : Regime) (k : ℕ)
    (parent_unique : ∀ (v w : Space 2) (s t : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {A B C D : Port} (e : Bend A B) (f : Bend C D) (a b : Placement)
    (ha : (a,.bend e) ∈ stagePieces g (k+1)) (hb : (b,.bend f) ∈ stagePieces g (k+1))
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    {s t : I} (hit : stagePath g (k+1) v (a.time s)=stagePath g (k+1) w (b.time t)) :
    a.time s=b.time t ∧ v=w :=
  split_bend_collision g k parent_unique (step_bend_kind (stage_bend_step g k e a ha))
    (step_bend_kind (stage_bend_step g k f b hb)) ha hb hv hw hit

end Shortcut.Tube
