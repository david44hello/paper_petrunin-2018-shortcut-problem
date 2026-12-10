/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.BendOrigins
public import Shortcut.Tube.BendReadout
public import Shortcut.Tube.WordEnumeration

/-! # Distinguishing separate copies of a single birth turn -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

private def endpointsIn (S : Multiset Port) : Primitive → Prop
  | .rod P _ _ => P ∈ S
  | .bend (A:=A) (B:=B) _ => A ∈ S ∧ B ∈ S

private def AllIn (p : Multiset Piece) (S : Multiset Port) := ∀ a ∈ p, endpointsIn S a.2

private lemma allIn_mono {p : Multiset Piece} {S T : Multiset Port} (h : AllIn p S)
    (hle : ∀ a ∈ S, a ∈ T) : AllIn p T := by
  rintro ⟨time,r⟩ hr
  have e := h _ hr
  cases r with
  | rod => exact hle _ e
  | bend => exact ⟨hle _ e.1,hle _ e.2⟩

private lemma allIn_join {p q : Multiset Piece} {S : Multiset Port}
    (h₁ : AllIn p S) (h₂ : AllIn q S) : AllIn (joinPieces p q) S := by
  intro a ha
  rcases Multiset.mem_add.mp ha with h|h <;> obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  · exact h₁ b hb
  · exact h₂ b hb

private lemma allIn_reverse {p : Multiset Piece} {S : Multiset Port} (h : AllIn p S) :
    AllIn (reversePieces p) S := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  exact h b hb

private lemma allIn_bend {A B : Port} (e : Bend A B) {S : Multiset Port} (ha : A ∈ S) (hb : B ∈ S) :
    AllIn (bendPiece e) S := by
  intro p hp
  obtain rfl := Multiset.mem_singleton.mp hp
  exact ⟨ha,hb⟩

private def Tracked (A B : Port) (p : Multiset Piece) :=
  A ∈ p.bind portsOf ∧ B ∈ p.bind portsOf ∧ AllIn p (p.bind portsOf)

private lemma tracked_three {A B C D E F : Port} {p q s : Multiset Piece} (r : Bend B C) (l : Bend D E)
    (h₁ : Tracked A B p) (h₂ : Tracked D C q) (h₃ : Tracked E F s) :
    Tracked A F (joinPieces (joinPieces (joinPieces (joinPieces p (bendPiece r))
      (reversePieces q)) (bendPiece l)) s) := by
  have eq (u v : Multiset Piece) : (joinPieces u v).bind portsOf = u.bind portsOf + v.bind portsOf := by
    simp [joinPieces,Multiset.bind_map,portsOf,liftPiece]
    rfl
  simp only [Tracked,eq,bendPiece,Multiset.singleton_bind,portsOf,Primitive.emit,add_zero,
    reversePieces,Multiset.bind_map,liftPiece]
  let S := p.bind portsOf + q.bind portsOf + s.bind portsOf
  have hp (a) (h : a ∈ p.bind portsOf) : a ∈ S := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))
  have hq (a) (h : a ∈ q.bind portsOf) : a ∈ S := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr h)))
  have hs (a) (h : a ∈ s.bind portsOf) : a ∈ S := Multiset.mem_add.mpr (.inr h)
  refine ⟨hp _ h₁.1,hs _ h₃.2.1,?_⟩
  exact allIn_join (allIn_join (allIn_join (allIn_join (allIn_mono h₁.2.2 hp)
    (allIn_bend r (hp _ h₁.2.1) (hq _ h₂.2.1))) (allIn_reverse (allIn_mono h₂.2.2 hq)))
    (allIn_bend l (hq _ h₂.1) (hs _ h₃.1))) (allIn_mono h₃.2.2 hs)

private lemma tracked_sweep {J : Port → Port → Type} (leaf : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece)
    (hl : ∀ {A B} (l : J A B) x y, Tracked A B (leaf l x y)) {A B} (s : Sweep J A B) (x y : ℝ) :
    Tracked A B (s.pieces leaf x y) := by
  induction s generalizing x y with
  | one l => exact hl l _ _
  | three a r b l c ha hb hc => exact tracked_three r l (ha _ _) (hb _ _) (hc _ _)

/-- Every endpoint port used by any bend of the constructed path occurs among
the globally enumerated rod ports. -/
theorem bend_window_ports (g : Regime) (k : ℕ) {a : Placement} {A B : Port} {e : Bend A B}
    (he : (a,.bend e) ∈ stagePieces g k) : A ∈ windowPorts g k ∧ B ∈ windowPorts g k := by
  have hh : Tracked (stages g k).entry (stages g k).exitPort (stagePieces g k) := by
    apply tracked_sweep
    intro _ _ l x y
    apply tracked_sweep
    rintro _ _ ⟨P⟩ x y
    simp [Tracked,rodPiece,portsOf,Primitive.emit,AllIn,endpointsIn]
  exact hh.2.2 _ he

/-- The underlying birth template before later normal offsets. -/
def BendOrigin.template {g : Regime} {k : ℕ} {A B : Port} {e : Bend A B} (O : BendOrigin g k e)
    (v : Space 2) (t : I) : Cylinder :=
  (roundBend O.parent (O.plane.atLevel (O.step+1)) O.plane.side (4*radius g (O.step+1))
    O.startSite O.endSite O.signs (flip O.signs O.axis)).run v t

/-- For arbitrary time windows over the same birth template, a sufficiently
short chord forces the exact same entry port, even for unrelated local times.
The separation threshold is taken from the global enumeration of actual rods. -/
theorem same_template_entry_port (g : Regime) (k : ℕ)
    {a b : Placement} {A B C D : Port} {e : Bend A B} {f : Bend C D}
    (he : (a,.bend e) ∈ stagePieces g k) (hf : (b,.bend f) ∈ stagePieces g k)
    (O : BendOrigin g k e) (Q : BendOrigin g k f) (hstep : Q.step = O.step)
    (hbase : Q.template = O.template) (v w : Space 2)
    (hv : ‖v‖ ≤ 7*radius g k/2) (hw : ‖w‖ ≤ 7*radius g k/2) (i j : I)
    (h : ‖v‖ + ‖w‖ + dist (stagePath g k v (a.time i)) (stagePath g k w (b.time j)) < 10*radius g k) :
    A=C := by
  by_contra hn
  obtain ⟨aa,ha⟩ := (mem_windowPorts_iff g k A).mp (bend_window_ports g k he).1
  obtain ⟨cc,hc⟩ := (mem_windowPorts_iff g k C).mp (bend_window_ports g k hf).1
  have hne : aa ≠ cc := fun h => hn (ha.symm.trans ((congrArg (addressPort g k) h).trans hc))
  have gap := address_center_gap g k hne
  rw [ha,hc] at gap
  have hM (w : Space 2) (t : I) : f.run w t = O.template (Q.offset w) t := by
    rw [← hbase]
    exact Q.model w t
  have hentry (u : Space 2) : (O.template u 0).2 = O.parent (slot O.startSite O.signs u) := by
    unfold BendOrigin.template
    rw [Path.source]
    rfl
  have hA : A 0 = O.parent (slot O.startSite O.signs (O.offset 0)) := by
    have hh : e.run 0 0 = O.template (O.offset 0) 0 := O.model 0 0
    rw [(e.run 0).source] at hh
    exact (congrArg Prod.snd hh).trans (hentry _)
  have hC : C 0 = O.parent (slot O.startSite O.signs (Q.offset 0)) := by
    have hh := hM 0 0
    rw [(f.run 0).source] at hh
    exact (congrArg Prod.snd hh).trans (hentry _)
  rw [stagePieces_run g k he,stagePieces_run g k hf] at h
  change ‖v‖ + ‖w‖ + dist (xyz (e.run v i)) (xyz (f.run w j)) < _ at h
  rw [hM, O.model] at h
  have hr := radius_pos g (O.step+1)
  let dir := ‖O.endSite-O.startSite‖⁻¹ • (O.endSite-O.startSite)
  have hn' : O.startSite ≠ O.endSite := by
    intro h
    have hd := O.spacing
    rw [h,sub_self,norm_zero] at hd
    linarith
  have hdir : ‖dir‖=1 := by simp [dir,norm_smul,sub_ne_zero.mpr (Ne.symm hn')]
  have fitw := Q.fits w hw
  rw [hstep] at fitw
  have eq := parallel_turn_port_gap O.parent O.parent_iso (O.plane.atLevel (O.step+1)) O.plane.side
    (4*radius g (O.step+1)) O.startSite O.endSite O.signs (flip O.signs O.axis)
    (by cases O.plane <;> norm_num [TurnPlane.side]) hn' (by linarith [O.spacing])
    (reflect_axis _ O.axis dir hdir (fun j hj => by simp [dir,PiLp.sub_apply,O.straight j hj]))
    O.offset Q.offset O.offset_iso Q.offset_iso v w
    (by linarith [O.fits v hv]) (by linarith) i j
  rw [← hA,← hC] at eq
  change dist (A 0) (C 0) - ‖v‖ - ‖w‖ ≤
    dist (xyz (O.template (O.offset v) i)) (xyz (O.template (Q.offset w) j)) at eq
  change ‖v‖ + ‖w‖ + dist (xyz (O.template (O.offset v) i)) (xyz (O.template (Q.offset w) j)) < _ at h
  linarith

end Shortcut.Tube
