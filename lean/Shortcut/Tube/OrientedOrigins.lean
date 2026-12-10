/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.OriginFrame

/-! # Orientation of the birth frames in a constructed sweep

A right station stays strictly above height one half and a left station
strictly below it. The station of any origin is the station of its birth
template, including after arbitrary inherited offset pulls. Thus the
geometric sign belongs to the same origin that supplies the frame.
-/

@[expose] public section
namespace Shortcut.Tube

private theorem station_sides (g : Regime) (k : ℕ) :
    a k+4*radius g k < 1/2 ∧ c k+4*radius g k < 1/2 ∧
    1/2 < b k-4*radius g k ∧ 1/2 < d k-4*radius g k := by
  have small (n : ℕ) : radius g n ≤ 1/10000 := by
    induction n with
    | zero => rfl
    | succ n ih => linarith [radius_contract g n, radius_pos g (n+1)]
  obtain ⟨_,ha,ha',_,hc,hc',hd,hd',_,hb,hb',_⟩ := planes_order k
  exact ⟨by linarith [small k], by linarith [small k],
    by linarith [small k], by linarith [small k]⟩

/-- Every origin of a bend on the right side of the central slab has sign +1. -/
theorem BendOrigin.side_of_right_station {g : Regime} {k : ℕ} {A B : Port} {e : Bend A B}
    (O : BendOrigin g k e) (h : 1/2 < e.station) : O.plane.side = 1 := by
  obtain ⟨ha,hc,_,_⟩ := station_sides g (O.step+1)
  have loc : e.station = O.plane.atLevel (O.step+1) - O.plane.side * (4*radius g (O.step+1)) :=
    O.tag.station
  cases eq : O.plane <;> simp [eq,TurnPlane.atLevel,TurnPlane.side] at loc ⊢ <;> linarith

/-- Every origin of a bend on the left side of the central slab has sign -1. -/
theorem BendOrigin.side_of_left_station {g : Regime} {k : ℕ} {A B : Port} {e : Bend A B}
    (O : BendOrigin g k e) (h : e.station < 1/2) : O.plane.side = -1 := by
  obtain ⟨_,_,hb,hd⟩ := station_sides g (O.step+1)
  have loc : e.station = O.plane.atLevel (O.step+1) - O.plane.side * (4*radius g (O.step+1)) :=
    O.tag.station
  cases eq : O.plane <;> simp [eq,TurnPlane.atLevel,TurnPlane.side] at loc ⊢ <;> linarith

/-- The entry and exit port isometries at each leaf, and a correctly signed
birth-frame witness at each of the two turns in a three-part sweep. -/
def Sweep.OrientedOrigins {J : Port → Port → Type} (g : Regime) (k : ℕ)
    (leaf : ∀ {A B}, J A B → Prop) {A B} : Sweep J A B → Prop
  | .one l => Isometry A ∧ Isometry B ∧ leaf l
  | .three a r m l b => a.OrientedOrigins g k leaf ∧
      (∃ O : BendOrigin g k r, O.plane.side = 1) ∧ m.OrientedOrigins g k leaf ∧
      (∃ O : BendOrigin g k l, O.plane.side = -1) ∧ b.OrientedOrigins g k leaf

abbrev OrientedInnerOrigins (g : Regime) (k : ℕ) {A B} (l : Inner A B) :=
  l.OrientedOrigins g k (fun _ ↦ True)

private theorem orient_sweep {g : Regime} {k : ℕ} {J : Port → Port → Type}
    {old check newLeaf : ∀ {A B}, J A B → Prop} {A B} (t : Sweep J A B)
    {lo hi : ℝ} (hl : lo < 1/2) (hr : 1/2 < hi)
    (orig : t.HasOrigins g k old) (cuts : t.Check check (· ≤ lo) (hi ≤ ·))
    (atLeaf : ∀ {A B} (l : J A B), old l → check l → newLeaf l) :
    t.OrientedOrigins g k newLeaf := by
  induction t with
  | one l => exact ⟨orig.1,orig.2.1,atLeaf l orig.2.2 cuts⟩
  | three a r m l b ha hm hb =>
    obtain ⟨oa,⟨Or⟩,om,⟨Ol⟩,ob⟩ := orig
    obtain ⟨ca,cr,cm,cl,cb⟩ := cuts
    exact ⟨ha oa ca,⟨Or,Or.side_of_right_station (hr.trans_le cr)⟩,hm om cm,
      ⟨Ol,Ol.side_of_left_station (cl.trans_lt hl)⟩,hb ob cb⟩

/-- Both scale schedules carry correctly oriented birth frames at every
outer and inner bend occurrence, including all retained parent bends. -/
theorem stages_oriented_origins (g : Regime) (k : ℕ) :
    (stages g k).itinerary.OrientedOrigins g k (OrientedInnerOrigins g k) := by
  obtain ⟨ha,hc,hb,hd⟩ := station_sides g k
  apply orient_sweep _ ha hb (stages_bend_origins g k) (stages_safe g k)
  intro A B l orig cuts
  exact orient_sweep l hc hd orig cuts (fun _ _ _ ↦ trivial)

end Shortcut.Tube
