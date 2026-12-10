/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.RailOrigins
public import Shortcut.Tube.RodSeparation
import all Shortcut.Tube.Construction

/-! # Parent-time localization of inherited turns against child rods

The inclusions of rod intervals carry the actual old parameters. Distinct
primitive windows of a sweep meet only at their endpoints. Consequently a
collision whose two parent witnesses are an old turn and an old rod can only
occur at the corresponding endpoints.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

private def EndTime (t : I) : Prop := t=0 ∨ t=1

private theorem endpoint_of_extreme (p : Placement) {s : I} (h : EndTime (p.time s)) : EndTime s := by
  by_contra! hn
  have h0 : 0 < s := (bot_le : (0:I) ≤ s).lt_of_ne (fun he ↦ hn (Or.inl he.symm))
  have h1 : s < 1 := (le_top : s ≤ (1:I)).lt_of_ne (fun he ↦ hn (Or.inr he))
  rcases p.order with hp|hp
  · rcases h with he|he
    · exact (hp h0).not_ge (he.le.trans bot_le)
    · exact (hp h1).not_ge (le_top.trans he.ge)
  · rcases h with he|he
    · exact (hp h1).not_ge (he.le.trans bot_le)
    · exact (hp h0).not_ge (le_top.trans he.ge)

private def WindowOrder (ps : Multiset Piece) : Prop :=
  ∀ a ∈ ps, ∀ b ∈ ps, ∀ s t : I, a.1.time s = b.1.time t → a=b ∨ EndTime s ∧ EndTime t

private theorem window_single (a : Piece) : WindowOrder {a} := by
  intro p hp q hq s t _
  exact Or.inl ((Multiset.mem_singleton.mp hp).trans (Multiset.mem_singleton.mp hq).symm)

private theorem window_map {ps : Multiset Piece} (h : WindowOrder ps) (f : Placement) :
    WindowOrder (ps.map (liftPiece f)) := by
  intro a ha b hb s t he
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hb
  have hi : Function.Injective f.time := f.order.elim StrictMono.injective StrictAnti.injective
  exact (h p hp q hq s t (hi he)).imp (congrArg (liftPiece f)) id

private theorem different_halves {a b : Piece} {s t : I}
    (he : (liftPiece Placement.left a).1.time s = (liftPiece Placement.right b).1.time t) :
    EndTime s ∧ EndTime t := by
  have eq := congrArg Subtype.val he
  change (a.1.time s : ℝ)/2 = ((b.1.time t : ℝ)+1)/2 at eq
  exact ⟨endpoint_of_extreme a.1 (Or.inr (Subtype.ext (by
    change (a.1.time s : ℝ)=1; linarith [(a.1.time s).2.2,(b.1.time t).2.1]))),
    endpoint_of_extreme b.1 (Or.inl (Subtype.ext (by
    change (b.1.time t : ℝ)=0; linarith [(a.1.time s).2.2,(b.1.time t).2.1])))⟩

private theorem window_join {rs ss : Multiset Piece} (hr : WindowOrder rs) (hs : WindowOrder ss) :
    WindowOrder (joinPieces rs ss) := by
  intro a ha b hb s t he
  rcases Multiset.mem_add.mp ha with ha|ha <;> rcases Multiset.mem_add.mp hb with hb|hb
  · exact window_map hr Placement.left a ha b hb s t he
  · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hb
    exact Or.inr (different_halves he)
  · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hb
    exact Or.inr (different_halves he.symm).symm
  · exact window_map hs Placement.right a ha b hb s t he

private theorem window_of_sweep {J : Port → Port → Type}
    (emit : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece)
    (hl : ∀ {A B} (l : J A B) x y, WindowOrder (emit l x y)) {A B} (l : Sweep J A B) (x y : ℝ) :
    WindowOrder (l.pieces emit x y) := by
  induction l generalizing x y with
  | one l => exact hl l x y
  | three a r m l b ha hm hb =>
    apply window_join _ (hb _ y)
    apply window_join _ (window_single (Placement.whole,Primitive.bend l))
    exact window_join (window_join (ha x _) (window_single (Placement.whole,Primitive.bend r)))
      (window_map (hm _ _) Placement.rev)

/-- Equality of global times from distinct primitive windows forces both
primitive parameters to be endpoints. The windows themselves carry reversal. -/
theorem stage_windows_endpoint (g : Regime) (k : ℕ) {p q : Piece}
    (hp : p ∈ stagePieces g k) (hq : q ∈ stagePieces g k) (hne : p ≠ q)
    (s t : I) (he : p.1.time s=q.1.time t) : (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have h : WindowOrder (stagePieces g k) :=
    window_of_sweep _ (fun l x y ↦ window_of_sweep rodPiece
      (by rintro _ _ ⟨P⟩ a b; exact window_single _) l x y) _ 0 1
  exact (h p hp q hq s t he).resolve_left hne

private def Found (ps : Multiset Piece) (r : Rail) := ∃ t : Placement, (t,.rod r.port r.lo r.hi) ∈ ps

private theorem found_join {p q : Multiset Piece} {r : Rail} :
    Found (joinPieces p q) r ↔ Found p r ∨ Found q r := by
  constructor
  · rintro ⟨t,h⟩
    rcases Multiset.mem_add.mp h with h|h
    · obtain ⟨⟨t',v⟩,hv,e⟩ := Multiset.mem_map.mp h
      obtain rfl := congrArg Prod.snd e; exact Or.inl ⟨t',hv⟩
    · obtain ⟨⟨t',v⟩,hv,e⟩ := Multiset.mem_map.mp h
      obtain rfl := congrArg Prod.snd e; exact Or.inr ⟨t',hv⟩
  · rintro (⟨t,h⟩|⟨t,h⟩)
    · exact ⟨_,Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨_,h,rfl⟩))⟩
    · exact ⟨_,Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨_,h,rfl⟩))⟩

private theorem found_reverse {p : Multiset Piece} {r : Rail} :
    Found (reversePieces p) r ↔ Found p r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨⟨t',v⟩,hv,eq⟩ := Multiset.mem_map.mp h
    obtain rfl := congrArg Prod.snd eq; exact ⟨t',hv⟩
  · rintro ⟨t,h⟩; exact ⟨_,Multiset.mem_map.mpr ⟨_,h,rfl⟩⟩

private theorem not_found_bend {A B : Port} (e : Bend A B) (r : Rail) : ¬ Found (bendPiece e) r := by
  rintro ⟨t,h⟩
  have eq := congrArg Prod.snd (Multiset.mem_singleton.mp h)
  contradiction

/-- The list of cut rods and the placed windows describe the same occurrences
as far as membership is concerned. -/
theorem mem_rod_window_iff (g : Regime) (k : ℕ) (r : Rail) :
    (∃ t : Placement, (t,.rod r.port r.lo r.hi) ∈ stagePieces g k) ↔
      r ∈ outerRails (stages g k).itinerary 0 1 := by
  have inner {A B} (l : Inner A B) (x y : ℝ) :
      Found (l.pieces rodPiece x y) r ↔ r ∈ innerRails l x y := by
    induction l generalizing x y with
    | one rod =>
      cases rod
      cases r
      simp [Found,Sweep.pieces,rodPiece,innerRails,Rail.mk.injEq,eq_comm]
    | three a R m L b ha hm hb =>
      simp only [Sweep.pieces,found_join,found_reverse,not_found_bend,or_false,ha,hm,hb,innerRails,
        List.mem_append,List.mem_reverse]
  suffices ∀ {A B} (l : Outer A B) (x y : ℝ), Found (l.pieces (Sweep.pieces rodPiece) x y) r ↔
      r ∈ outerRails l x y from this _ _ _
  intro A B l
  induction l with
  | one l => exact inner l
  | three a R m L b ha hm hb =>
    intro x y
    simp only [Sweep.pieces,found_join,found_reverse,not_found_bend,or_false,ha,hm,hb,outerRails,
      List.mem_append,List.mem_reverse]

/-- For an inherited turn versus a child rod, previous-stage unique time
forces a contact at a primitive endpoint on *both* pieces. The parent normal
coordinates and the actual parent rod window are derived from the substitution. -/
theorem inherited_turn_rod_endpoints (g : Regime) (k : ℕ)
    (uniqueTime : ∀ v w : Space 2, ∀ s t : I, ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {A B : Port} {e : Bend A B} {π : Placement} (hp : (π,.bend e) ∈ stagePieces g k)
    {j : ℕ} (hj : j ≤ 2*multiplicity g k) {off : ℝ} (ho : |off| ≤ 10)
    {r : Rail} (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1)
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    (t : I) {x : ℝ} (hx : x ∈ Icc r.lo r.hi)
    (hit : e.run (label g k j off v) t = (x,r.port w)) :
    (t=0 ∨ t=1) ∧ (x=r.lo ∨ x=r.hi) := by
  obtain ⟨i,hi,p,hm,hclass,hlo,hhi,_,_⟩ := stage_rail_parent_interval g k hr
  obtain ⟨π',hπ'⟩ := (mem_rod_window_iff g k p).mpr hm
  have hex : ∃ u : Space 2, ‖u‖ ≤ thin g k ∧ r.port w = p.port u := by
    rcases hclass with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩ <;> rw [he] <;>
      exact ⟨_,small_slot g k i (by omega) (by norm_num) _ w hw,rfl⟩
  obtain ⟨u,hu,he⟩ := hex
  have hnot : (π,Primitive.bend e) ≠ (π',Primitive.rod p.port p.lo p.hi) := by intro eq; injection eq with _ hp; contradiction
  have hx' : x ∈ Icc p.lo p.hi := ⟨hlo.trans hx.1,hx.2.trans hhi⟩
  obtain ⟨ξ,hξ⟩ : (x,p.port u) ∈ range (Path.segment (p.lo,p.port u) (p.hi,p.port u)) := by
    rw [Path.range_segment,segment_eq_image_lineMap]
    obtain ⟨ξ,hξ,hval⟩ : x ∈ AffineMap.lineMap p.lo p.hi '' Icc (0:ℝ) 1 := by
      rw [← segment_eq_image_lineMap,segment_eq_Icc (hx'.1.trans hx'.2)]; exact hx'
    refine ⟨ξ,hξ,Prod.ext hval ?_⟩
    rw [AffineMap.lineMap_apply_module]
    change (1-ξ) • p.port u + ξ • p.port u = _
    rw [← add_smul,sub_add_cancel,one_smul]
  have ht : π.time t = π'.time ξ := by
    apply uniqueTime (label g k j off v) u
    · have hh := small_slot g k j (by omega) ho (trackSigns (width g k) j) v hv
      change ‖label g k j off v‖ ≤ thin g k at hh
      dsimp [thin] at hh
      linarith [radius_pos g k]
    · dsimp [thin] at hu
      linarith [radius_pos g k]
    · rw [stagePieces_run g k hp,stagePieces_run g k hπ']
      exact congrArg xyz (hit.trans ((congrArg (x, ·) he).trans hξ.symm))
  obtain ⟨ht',hξ'⟩ := stage_windows_endpoint g k hp hπ' hnot t ξ ht
  refine ⟨ht',?_⟩
  rcases hξ' with rfl|rfl <;> simp only [Path.source,Path.target,Prod.mk.injEq] at hξ
  · left; linarith [hξ.1, hx.1]
  · right; linarith [hξ.1,hx.2]

end Shortcut.Tube
