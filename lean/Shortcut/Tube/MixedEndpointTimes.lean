/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedWindows
public import Shortcut.Tube.MixedContacts
public import Shortcut.Tube.WordEnumeration
import all Shortcut.Tube.RodSeparation

/-! # Synchronizing primitive endpoint contacts with the stage clock -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- A longitudinal rod represents this *actual time* of the swept path. -/
def RodAt (ps : Multiset Piece) (t : I) : Prop :=
  ∃ (π : Placement) (P : Port) (x y : ℝ) (u : I), (π,.rod P x y) ∈ ps ∧ π.time u=t

private theorem RodAt.lift {ps : Multiset Piece} {t : I} (h : RodAt ps t) (f : Placement) :
    RodAt (ps.map (liftPiece f)) (f.time t) := by
  obtain ⟨π,P,x,y,u,hp,rfl⟩ := h
  exact ⟨_,P,x,y,u,Multiset.mem_map.mpr ⟨(π,.rod P x y),hp,rfl⟩,rfl⟩

private theorem RodAt.join_left {ps qs : Multiset Piece} {t : I} (h : RodAt ps t) :
    RodAt (joinPieces ps qs) (Placement.left.time t) := by
  obtain ⟨p,P,x,y,u,hp,he⟩ := h.lift Placement.left
  exact ⟨p,P,x,y,u,Multiset.mem_add.mpr (Or.inl hp),he⟩

private theorem RodAt.join_right {ps qs : Multiset Piece} {t : I} (h : RodAt qs t) :
    RodAt (joinPieces ps qs) (Placement.right.time t) := by
  obtain ⟨p,P,x,y,u,hp,he⟩ := h.lift Placement.right
  exact ⟨p,P,x,y,u,Multiset.mem_add.mpr (Or.inr hp),he⟩

private structure RodEnds (ps : Multiset Piece) : Prop where
  start : RodAt ps 0
  finish : RodAt ps 1
  covers : ∀ p ∈ ps, ∀ t : I, t=0 ∨ t=1 → RodAt ps (p.1.time t)

private theorem rodEnds_reverse {s : Multiset Piece} (h : RodEnds s) : RodEnds (reversePieces s) where
  start := by simpa [reversePieces,Placement.rev] using h.finish.lift Placement.rev
  finish := by simpa [reversePieces,Placement.rev] using h.start.lift Placement.rev
  covers := by
    intro p hp t ht
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hp
    exact (h.covers q hq t ht).lift Placement.rev

private theorem rodEnds_bridge {p q : Multiset Piece} (hp : RodEnds p) (hq : RodEnds q)
    {A B : Port} (e : Bend A B) :
    RodEnds (joinPieces (joinPieces p (bendPiece e)) q) where
  start := by
    have h := (hp.start.join_left (qs := bendPiece e)).join_left (qs := q)
    convert h using 1; apply Subtype.ext; norm_num [Placement.left]
  finish := by
    have h := hq.finish.join_right (ps := joinPieces p (bendPiece e))
    convert h using 1; apply Subtype.ext; norm_num [Placement.right]
  covers := by
    intro z hz t ht
    rcases Multiset.mem_add.mp hz with hz|hz
    · obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
      rcases Multiset.mem_add.mp hw with hw|hw
      · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hw
        exact (hp.covers b hb t ht).join_left.join_left
      · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hw
        obtain rfl := Multiset.mem_singleton.mp hb
        rcases ht with rfl|rfl
        · have h := (hp.finish.join_left (qs := bendPiece e)).join_left (qs := q)
          convert h using 1; apply Subtype.ext; norm_num [liftPiece,Placement.comp,Placement.left,Placement.right,Placement.whole]
        · have h := hq.start.join_right (ps := joinPieces p (bendPiece e))
          convert h using 1; apply Subtype.ext; norm_num [liftPiece,Placement.comp,Placement.left,Placement.right,Placement.whole]
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hz
      exact (hq.covers b hb t ht).join_right

private theorem rodEnds_sweep {J : Port → Port → Type}
    (emit : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece)
    (hl : ∀ {A B} (l : J A B) x y, RodEnds (emit l x y))
    {A B} (l : Sweep J A B) (x y : ℝ) : RodEnds (l.pieces emit x y) := by
  induction l generalizing x y with
  | one l => exact hl l x y
  | three a r m b c ha hm hc =>
    exact rodEnds_bridge (rodEnds_bridge (ha _ _) (rodEnds_reverse (hm _ _)) r) (hc _ _) b

private theorem rodEnds_stage (g : Regime) (k : ℕ) : RodEnds (stagePieces g k) := by
  apply rodEnds_sweep
  intro A B l x y
  apply rodEnds_sweep
  have base (P : Port) (a b : ℝ) : RodEnds (rodPiece (.line P) a b) := by
    have h (t : I) : RodAt (rodPiece (.line P) a b) t :=
      ⟨Placement.whole,P,a,b,t,Multiset.mem_singleton_self _,rfl⟩
    exact ⟨h 0,h 1,fun _ _ t _ ↦ h _⟩
  intro A B r a b
  cases r
  exact base _ a b

/-- Every primitive endpoint shares its exact stage time with an actual
rod occurrence, including endpoints inside nested reversed subwords. -/
theorem stage_endpoint_on_rod (g : Regime) (k : ℕ) {p : Piece} (hp : p ∈ stagePieces g k)
    {t : I} (ht : t=0 ∨ t=1) : RodAt (stagePieces g k) (p.1.time t) :=
  (rodEnds_stage g k).covers p hp t ht

/-- Rod-representable times have unique parameters throughout the enlarged
tube. This applies to every primitive endpoint, including turn endpoints. -/
theorem same_time_on_rods (g : Regime) (k : ℕ) {s t : I}
    (hs : RodAt (stagePieces g k) s) (ht : RodAt (stagePieces g k) t)
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g k) (hw : ‖w‖ ≤ 7/2*radius g k)
    (hit : stagePath g k v s = stagePath g k w t) : s=t ∧ v=w := by
  obtain ⟨a,P,x,y,i,ha,rfl⟩ := hs
  obtain ⟨b,Q,x',y',j,hb,rfl⟩ := ht
  have hp : P ∈ portsOf (a,.rod P x y) := Multiset.mem_singleton_self _
  have hq : Q ∈ portsOf (b,.rod Q x' y') := Multiset.mem_singleton_self _
  have hP : P ∈ windowPorts g k := Multiset.mem_bind.mpr ⟨_,ha,hp⟩
  have hQ : Q ∈ windowPorts g k := Multiset.mem_bind.mpr ⟨_,hb,hq⟩
  have hc := hit
  rw [stagePieces_run g k ha,stagePieces_run g k hb,rod_eval,rod_eval] at hc
  have pq : P=Q := by
    by_contra hn
    have h := windowPorts_rod_gap g k hP hQ hn (AffineMap.lineMap x y (i:ℝ)) (AffineMap.lineMap x' y' (j:ℝ)) v w
    rw [hc,dist_self] at h
    linarith [radius_pos g k]
  subst Q
  have he := same_window g k (windowPorts_nodup g k) ha hb hp hq
  have hab := congrArg Prod.fst he
  change a=b at hab
  subst b
  have hprim := congrArg Prod.snd he
  obtain ⟨_,hxx,hyy⟩ := Primitive.rod.inj hprim
  subst x'; subst y'
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj (xyz_injective hc)
  have hxy := stage_rail_extents g k ⟨P,x,y⟩ ((mem_rod_window_iff g k _).mp ⟨a,ha⟩)
  have hpos : 0 < y-x := by dsimp at hxy; linarith
  have hij : i=j := by
    apply Subtype.ext
    simp only [AffineMap.lineMap_apply_module,smul_eq_mul] at he₁
    exact mul_right_cancel₀ hpos.ne' (show (i:ℝ)*(y-x) = (j:ℝ)*(y-x) by linarith)
  obtain ⟨addr,haddr⟩ := (mem_windowPorts_iff g k P).mp hP
  rw [← haddr] at he₂
  exact ⟨congrArg a.time hij,(addressPort_isometry g k addr).injective he₂⟩

end Shortcut.Tube
