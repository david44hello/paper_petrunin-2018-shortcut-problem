/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.ParallelVisits
public import Shortcut.Tube.MixedEndpointTimes

/-! # Wide collisions between two inherited copies of the same birth template -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

theorem windows_eq_of_ends (g : Regime) (k : ℕ) {p q : Piece}
    (hp : p ∈ stagePieces g k) (hq : q ∈ stagePieces g k)
    (h₀ : p.1.time 0=q.1.time 0) (h₁ : p.1.time 1=q.1.time 1) : p=q := by
  by_contra hn
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have h : p.1.time m ∈ uIcc (p.1.time 0) (p.1.time 1) := by
    rcases p.1.order with inc|dec
    · exact mem_uIcc.mpr (Or.inl ⟨inc.monotone bot_le,inc.monotone le_top⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨dec.antitone le_top,dec.antitone bot_le⟩)
  rw [h₀,h₁] at h
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc (f:=q.1.time) q.1.cont.continuousOn h
  rcases (stage_windows_endpoint g k hp hq hn m t ht.symm).1 with h|h <;>
    have e := congrArg Subtype.val h <;> norm_num [m] at e

/-- The same-time conclusion here is in *global stage time*. The two input
windows may be unrelated occurrences in the normalized traversal; equality
of their templates refers to the physical birth bend before suffix offsets. -/
theorem same_template_collision (g : Regime) (k : ℕ)
    {a b : Placement} {A B C D : Port} {e : Bend A B} {f : Bend C D}
    (he : (a,.bend e) ∈ stagePieces g k) (hf : (b,.bend f) ∈ stagePieces g k)
    (E : BendOrigin g k e) (F : BendOrigin g k f) (hstep : F.step=E.step)
    (hbase : F.template=E.template)
    {s t : I} {v w : Space 2} (hv : ‖v‖ ≤ 7*radius g k/2) (hw : ‖w‖ ≤ 7*radius g k/2)
    (hit : stagePath g k v (a.time s) = stagePath g k w (b.time t)) :
    a.time s=b.time t ∧ v=w := by
  have rep (n : I) : f.run w n = E.template (F.offset w) n := by
    rw [← hbase]
    exact F.model w n
  have localHit := hit
  rw [stagePieces_run g k he,stagePieces_run g k hf] at localHit
  have hraw : e.run v s = f.run w t := xyz_injective localHit
  rw [rep,E.model] at hraw
  have fits := F.fits w hw
  rw [hstep] at fits
  have inj := grid_turn_injective E.parent E.parent_iso (E.plane.atLevel (E.step+1)) E.plane.side
    (radius g (E.step+1)) (radius_pos ..) E.startSite E.endSite E.axis E.signs
    (by cases E.plane <;> norm_num [TurnPlane.side]) E.spacing E.straight
  have hst := inj (x₁:=(s,E.offset v)) (x₂:=(t,F.offset w))
    ⟨trivial,by simpa using E.fits v hv⟩ ⟨trivial,by simpa using fits⟩ hraw
  obtain ⟨ht,ho⟩ := Prod.mk.inj hst
  have endpoints (i : I) (hi : i=0 ∨ i=1) : a.time i=b.time i ∧ v=w := by
    have hcur : stagePath g k v (a.time i) = stagePath g k w (b.time i) := by
      rw [stagePieces_run g k he,stagePieces_run g k hf]
      apply congrArg xyz
      change e.run v i = f.run w i
      rw [rep]
      exact (E.model v i).trans (congrArg (fun z => E.template z i) ho)
    exact same_time_on_rods g k (stage_endpoint_on_rod g k he hi) (stage_endpoint_on_rod g k hf hi)
      (by linarith) (by linarith) hcur
  have h₀ := endpoints 0 (.inl rfl)
  have h₁ := endpoints 1 (.inr rfl)
  have hwin := windows_eq_of_ends g k he hf h₀.1 h₁.1
  have hab : a=b := congrArg Prod.fst hwin
  exact ⟨by rw [hab,ht],h₀.2⟩

/-- A short chord between possibly distinct inherited copies of one template
forces a *single chronological window*. This uses global occurrence separation
at the entry rods and actual endpoint times at both ends of the bend. -/
theorem same_template_close_window (g : Regime) (k : ℕ)
    {a b : Placement} {A B C D : Port} {e : Bend A B} {f : Bend C D}
    (he : (a,.bend e) ∈ stagePieces g k) (hf : (b,.bend f) ∈ stagePieces g k)
    (E : BendOrigin g k e) (F : BendOrigin g k f) (hstep : F.step=E.step)
    (hbase : F.template=E.template)
    {s t : I} {v w : Space 2} (hv : ‖v‖ ≤ 7*radius g k/2) (hw : ‖w‖ ≤ 7*radius g k/2)
    (h : ‖v‖ + ‖w‖ + dist (stagePath g k v (a.time s)) (stagePath g k w (b.time t)) < 10*radius g k) :
    (a,Primitive.bend e)=(b,Primitive.bend f) := by
  have hac := same_template_entry_port g k he hf E F hstep hbase v w hv hw s t h
  have rep (i : I) : f.run 0 i = E.template (F.offset 0) i := by rw [←hbase]; exact F.model 0 i
  let entry := fun z : Space 2 => E.parent (slot E.startSite E.signs z)
  have entry_eq (z : Space 2) : (E.template z 0).2 = entry z := by
    unfold BendOrigin.template
    rw [Path.source]
    rfl
  have hs₁ : A 0 = entry (E.offset 0) := by
    have hh : e.run 0 0 = E.template (E.offset 0) 0 := E.model 0 0
    rw [(e.run 0).source] at hh
    exact (congrArg Prod.snd hh).trans (entry_eq _)
  have hs₂ : C 0 = entry (F.offset 0) := by
    have hh := rep 0
    rw [(f.run 0).source] at hh
    exact (congrArg Prod.snd hh).trans (entry_eq _)
  have hinj : Function.Injective entry := E.parent_iso.injective.comp (slot_isometry _ _).injective
  have hzero := hinj (hs₁.symm.trans ((congrArg (fun P : Port => P 0) hac).trans hs₂))
  have ends (i : I) (hi : i=0 ∨ i=1) : a.time i=b.time i := by
    have hcur : stagePath g k 0 (a.time i) = stagePath g k 0 (b.time i) := by
      rw [stagePieces_run g k he,stagePieces_run g k hf]
      apply congrArg xyz
      change e.run 0 i = f.run 0 i
      rw [rep]
      exact (E.model 0 i).trans (congrArg (fun z => E.template z i) hzero)
    have hbnd : ‖(0:Space 2)‖ ≤ 7/2*radius g k := by rw [norm_zero]; linarith [radius_pos g k]
    exact (same_time_on_rods g k (stage_endpoint_on_rod g k he hi)
      (stage_endpoint_on_rod g k hf hi) hbnd hbnd hcur).1
  exact windows_eq_of_ends g k he hf (ends 0 (.inl rfl)) (ends 1 (.inr rfl))

end Shortcut.Tube
