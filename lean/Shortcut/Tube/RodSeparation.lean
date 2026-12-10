/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction

/-! # Parameter intervals of the actual rods and turns

Each primitive parameter is placed in the global time of the nested Path.trans
construction. A reversed middle branch reverses this placement. The resulting
rod-port multiset agrees with the construction's occurrence count.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- The chronological interval occupied by a subpath, parametrized by its own
unit time. Placement can reverse orientation. -/
structure Placement where
  time : I → I
  cont : Continuous time
  order : StrictMono time ∨ StrictAnti time

namespace Placement
def whole : Placement := ⟨id,continuous_id,Or.inl strictMono_id⟩
def left : Placement where
  time u := ⟨(u:ℝ)/2,⟨by linarith [u.2.1],by linarith [u.2.2]⟩⟩
  cont := by fun_prop
  order := Or.inl (fun _ _ h => div_lt_div_of_pos_right (show (_:ℝ) < _ from h) (by norm_num))
def right : Placement where
  time u := ⟨((u:ℝ)+1)/2,⟨by linarith [u.2.1],by linarith [u.2.2]⟩⟩
  cont := by fun_prop
  order := Or.inl (fun _ _ h => div_lt_div_of_pos_right (add_lt_add_left (show (_:ℝ) < _ from h) 1) (by norm_num))
def rev : Placement where
  time := unitInterval.symm
  cont := by fun_prop
  order := Or.inr (fun _ _ h => sub_lt_sub_left (show (_:ℝ) < _ from h) 1)
def comp (f g : Placement) : Placement where
  time := f.time ∘ g.time
  cont := f.cont.comp g.cont
  order := by
    rcases f.order with hf|hf <;> rcases g.order with hg|hg
    · exact Or.inl (hf.comp hg)
    · exact Or.inr (hf.comp_strictAnti hg)
    · exact Or.inr (hf.comp_strictMono hg)
    · exact Or.inl (hf.comp hg)

private theorem at_left {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (t : I) : (p.trans q) (left.time t) = p t := by
  rw [Path.trans_apply,dite_eq_left (by change (t:ℝ)/2 ≤ 1/2; linarith [t.2.2])]
  congr 1
  apply Subtype.ext
  change 2*((t:ℝ)/2) = _
  ring

private theorem at_right {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (t : I) : (p.trans q) (right.time t) = q t := by
  rw [Path.trans_apply]
  split
  · rename_i h
    change ((t:ℝ)+1)/2 ≤ 1/2 at h
    have ht : t=0 := Subtype.ext (by change (t:ℝ)=0; linarith [t.2.1])
    subst t
    convert p.target.trans q.source.symm using 2
    apply Subtype.ext
    norm_num [right]
  · congr 1
    apply Subtype.ext
    change 2*(((t:ℝ)+1)/2)-1 = _
    ring

end Placement

/-- A primitive horizontal leg or an entire three-piece bend, together with
the exact placement in the assembled path. -/
inductive Primitive
  | rod (port : Port) (lo hi : ℝ)
  | bend {A B : Port} (e : Bend A B)

def Primitive.run : Primitive → Space 2 → I → Cylinder
  | .rod P x y,v,t => Rod.run (.line P) x y v t
  | .bend e,v,t => e.run v t

abbrev Piece := Placement × Primitive
def liftPiece (f : Placement) (p : Piece) : Piece := (f.comp p.1,p.2)
def joinPieces (s t : Multiset Piece) :=
  s.map (liftPiece Placement.left) + t.map (liftPiece Placement.right)
def reversePieces (s : Multiset Piece) := s.map (liftPiece Placement.rev)
def bendPiece {A B : Port} (e : Bend A B) : Multiset Piece :=
  {(Placement.whole,.bend e)}

/-- All primitive occurrences, retaining the times of the recursion, including
motion through inherited turns. -/
def Sweep.pieces {J : Port → Port → Type}
    (leaf : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece)
    {A B} : Sweep J A B → ℝ → ℝ → Multiset Piece
  | .one l,x,y => leaf l x y
  | .three a r b l c,x,y =>
    joinPieces (joinPieces (joinPieces (joinPieces (a.pieces leaf x r.station) (bendPiece r))
      (reversePieces (b.pieces leaf l.station r.station))) (bendPiece l)) (c.pieces leaf l.station y)

def rodPiece : {A B : Port} → Rod A B → ℝ → ℝ → Multiset Piece
  | _,_,.line P,x,y => {(Placement.whole,.rod P x y)}

def stagePieces (g : Regime) (k : ℕ) : Multiset Piece :=
  (stages g k).itinerary.pieces (Sweep.pieces rodPiece) 0 1

private def Carries (ps : Multiset Piece) (p : Space 2 → I → Cylinder) :=
  ∀ a ∈ ps, ∀ v t, p v (a.1.time t) = a.2.run v t

private lemma carries_join {A B C : Space 2 → Cylinder}
    {p : ∀ v, Path (A v) (B v)} {q : ∀ v, Path (B v) (C v)} {rs ss}
    (hp : Carries rs (fun v => p v)) (hq : Carries ss (fun v => q v)) :
    Carries (joinPieces rs ss) (fun v => (p v).trans (q v)) := by
  intro a ha v t
  rcases Multiset.mem_add.mp ha with h|h <;> obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  · exact (Placement.at_left ..).trans (hp b hb v t)
  · exact (Placement.at_right ..).trans (hq b hb v t)

private lemma carries_reverse {A B : Space 2 → Cylinder} {p : ∀ v, Path (A v) (B v)} {rs}
    (hp : Carries rs (fun v => p v)) : Carries (reversePieces rs) (fun v => (p v).symm) := by
  intro a ha v t
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  change p v (unitInterval.symm (unitInterval.symm (b.1.time t))) = _
  simpa [liftPiece] using hp b hb v t

private lemma carries_bend {A B : Port} (e : Bend A B) : Carries (bendPiece e) (fun v => e.run v) := by
  intro a ha
  obtain rfl := Multiset.mem_singleton.mp ha
  exact fun _ _ => rfl

private theorem carries_sweep {J : Port → Port → Type}
    (leaf : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece) (draw : Draw J)
    (hl : ∀ {A B} (l : J A B) x y, Carries (leaf l x y) (fun v => draw l x y v))
    {A B} (s : Sweep J A B) (x y) : Carries (s.pieces leaf x y) (fun v => s.run draw x y v) := by
  induction s generalizing x y with
  | one l => exact hl l x y
  | three a r b l c ha hb hc =>
    exact carries_join (carries_join (carries_join (carries_join (ha x _) (carries_bend r))
      (carries_reverse (hb _ _))) (carries_bend l)) (hc _ y)

theorem stagePieces_run (g : Regime) (k : ℕ) {a : Piece} (ha : a ∈ stagePieces g k)
    (v : Space 2) (t : I) : stagePath g k v (a.1.time t) = xyz (a.2.run v t) := by
  apply congrArg xyz
  apply carries_sweep (Sweep.pieces rodPiece) _ _ (stages g k).itinerary 0 1 a ha
  intro A B l x y
  apply carries_sweep rodPiece Rod.run _ l x y
  rintro _ _ ⟨P⟩ x y a ha
  obtain rfl := Multiset.mem_singleton.mp ha
  exact fun _ _ => rfl

private def CoversTime (ps : Multiset Piece) : Prop :=
  ∀ t : I, ∃ p ∈ ps, t ∈ range p.1.time

private lemma cover_join {s t : Multiset Piece} (hs : CoversTime s) (ht : CoversTime t) :
    CoversTime (joinPieces s t) := by
  intro u
  by_cases h : (u:ℝ) ≤ 1/2
  · let v : I := ⟨2*u,by constructor <;> linarith [u.2.1]⟩
    obtain ⟨p,hp,a,ha⟩ := hs v
    refine ⟨_,Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨p,hp,rfl⟩)),a,Subtype.ext ?_⟩
    change (p.1.time a : ℝ)/2 = _
    rw [ha]; change 2*(u:ℝ)/2=_; ring
  · let v : I := ⟨2*u-1,by constructor <;> linarith [u.2.2]⟩
    obtain ⟨p,hp,a,ha⟩ := ht v
    refine ⟨_,Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨p,hp,rfl⟩)),a,Subtype.ext ?_⟩
    change ((p.1.time a : ℝ)+1)/2 = _
    rw [ha]; change (2*(u:ℝ)-1+1)/2=_; ring

private lemma cover_reverse {s : Multiset Piece} (hc : CoversTime s) : CoversTime (reversePieces s) := by
  intro u
  obtain ⟨a,ha,t,ht⟩ := hc (unitInterval.symm u)
  exact ⟨_,Multiset.mem_map.mpr ⟨a,ha,rfl⟩,t,by
    change unitInterval.symm (a.1.time t) = u
    simp [ht]⟩

private lemma cover_bend {A B : Port} (e : Bend A B) : CoversTime (bendPiece e) :=
  fun t => ⟨_,Multiset.mem_singleton_self _,t,rfl⟩

private lemma cover_pieces {J : Port → Port → Type} (leaf : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece)
    (hl : ∀ {A B} (l : J A B) x y, CoversTime (leaf l x y))
    {A B} (s : Sweep J A B) (x y : ℝ) : CoversTime (s.pieces leaf x y) := by
  induction s generalizing x y with
  | one l => exact hl l x y
  | three a r b l c ha hb hc => exact cover_join (cover_join (cover_join (cover_join (ha _ _)
      (cover_bend r)) (cover_reverse (hb _ _))) (cover_bend l)) (hc _ _)

/-- The time windows exhaust the actual path, with the common time retained at joins. -/
theorem stagePieces_cover (g : Regime) (k : ℕ) (t : I) :
    ∃ a ∈ stagePieces g k, t ∈ range a.1.time := by
  apply cover_pieces (Sweep.pieces rodPiece) _ (stages g k).itinerary 0 1 t
  intro A B l x y
  apply cover_pieces rodPiece _ l x y
  rintro _ _ ⟨P⟩ x y t
  exact ⟨_,Multiset.mem_singleton_self _,t,rfl⟩

def Primitive.emit : Primitive → Multiset Port
  | .rod P _ _ => {P}
  | .bend _ => 0

def portsOf (a : Piece) : Multiset Port := a.2.emit

/-- All rod labels in their exact placement windows, with multiplicities. -/
def windowPorts (g : Regime) (k : ℕ) := (stagePieces g k).bind portsOf

private lemma same_window (g : Regime) (k : ℕ) {a b : Piece}
    (hnodup : (windowPorts g k).Nodup) (ha : a ∈ stagePieces g k) (hb : b ∈ stagePieces g k) {P : Port}
    (hp : P ∈ portsOf a) (hq : P ∈ portsOf b) : a=b := by
  by_contra hne
  have hnd := Multiset.nodup_bind.mp hnodup
  obtain ⟨l,hl,hpair⟩ := hnd.2
  rw [hl] at ha hb
  have dis {k : List Piece} (hk : k.Pairwise (fun x y => Disjoint (portsOf x) (portsOf y)))
      (xa : a ∈ k) (xb : b ∈ k) : Disjoint (portsOf a) (portsOf b) := by
    induction k with
    | nil => simp at xa
    | cons x xs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hk
      rcases List.mem_cons.mp xa with rfl|h₁
      · rcases List.mem_cons.mp xb with rfl|h₂
        · exact (hne rfl).elim
        · exact head _ h₂
      · rcases List.mem_cons.mp xb with rfl|h₂
        · exact (head _ h₁).symm
        · exact ih tail h₁ h₂
  exact Multiset.disjoint_left.mp (dis hpair ha hb) hp hq

private lemma rod_eval (P : Port) (x y : ℝ) (v : Space 2) (t : I) :
    (Primitive.rod P x y).run v t = (AffineMap.lineMap x y (t:ℝ),P v) := by
  apply Prod.ext
  · rfl
  · simp only [Primitive.run,Rod.run,Path.segment_apply,AffineMap.lineMap_apply_module,Prod.snd_add,Prod.smul_snd]
    rw [← add_smul,sub_add_cancel,one_smul]

/-- Rod/rod case of Lemma 2.3 on the actual global time parameter. -/
theorem horizontal_shortChord_of_port_gaps (g : Regime) (k : ℕ)
    (nd : (windowPorts g k).Nodup)
    (gap : ∀ P ∈ windowPorts g k, ∀ Q ∈ windowPorts g k, P ≠ Q →
      ∀ x y v w, 10*radius g k-‖v‖-‖w‖ ≤ dist (xyz (x,P v)) (xyz (y,Q w)))
    {a b : Placement} {P Q : Port} {x y x' y' : ℝ}
    (ha : (a,.rod P x y) ∈ stagePieces g k) (hb : (b,.rod Q x' y') ∈ stagePieces g k)
    (i j : I) (v w : Space 2) (hv : ‖v‖ ≤ radius g k) (hw : ‖w‖ ≤ radius g k)
    (h : dist (stagePath g k v (a.time i)) (stagePath g k w (b.time j)) < 5*radius g k)
    {t : I} (ht : t ∈ uIcc (a.time i) (b.time j)) :
    |stagePath g k 0 t 0 - stagePath g k v (a.time i) 0| < 5*radius g k := by
  have eh := h
  rw [stagePieces_run g k ha,stagePieces_run g k hb,rod_eval,rod_eval] at eh
  have he : P=Q := by
    by_contra hn
    have pP : P ∈ windowPorts g k := Multiset.mem_bind.mpr ⟨_,ha,Multiset.mem_singleton_self _⟩
    have pQ : Q ∈ windowPorts g k := Multiset.mem_bind.mpr ⟨_,hb,Multiset.mem_singleton_self _⟩
    have hg := gap P pP Q pQ hn (AffineMap.lineMap x y (i:ℝ)) (AffineMap.lineMap x' y' (j:ℝ)) v w
    linarith [radius_pos g k]
  subst Q
  have eqp := same_window g k nd ha hb (Multiset.mem_singleton_self P) (Multiset.mem_singleton_self P)
  cases eqp
  obtain ⟨u,hu,hut⟩ := intermediate_value_uIcc (f:=a.time) a.cont.continuousOn ht
  rw [←hut,stagePieces_run g k ha,stagePieces_run g k ha,rod_eval,rod_eval]
  let f := fun t : I => AffineMap.lineMap x y (t:ℝ)
  have hle : |f u - f i| ≤ |f j - f i| := by
    have eq (s t : I) : f s - f t = ((s:ℝ)-t)*(y-x) := by simp [f,AffineMap.lineMap_apply_module]; ring
    rw [eq,eq,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases mem_uIcc.mp hu with hh|hh
    · change (i:ℝ) ≤ u ∧ (u:ℝ) ≤ j at hh
      rw [abs_of_nonneg (by linarith : 0 ≤ (u:ℝ)-i),abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-i)]
      linarith
    · change (j:ℝ) ≤ u ∧ (u:ℝ) ≤ i at hh
      rw [abs_of_nonpos (by linarith : (u:ℝ)-i ≤ 0),abs_of_nonpos (by linarith : (j:ℝ)-i ≤ 0)]
      linarith
  have hc := PiLp.dist_apply_le (xyz (f i,P v)) (xyz (f j,P w)) 0
  change |f u - f i| < _
  rw [Real.dist_eq] at hc
  change |f i - f j| ≤ _ at hc
  rw [abs_sub_comm] at hc
  exact hle.trans_lt (hc.trans_lt eh)

end Shortcut.Tube
