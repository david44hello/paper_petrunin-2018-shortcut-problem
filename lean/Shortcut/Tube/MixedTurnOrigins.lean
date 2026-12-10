/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedVisits
public import Shortcut.Tube.RodSeparation

/-! # One-step provenance of the actual chronological bend windows

The alternatives retain the old window (for a pull) or an old rod occurrence
(for a fresh turn), the exact cell index and the normal map. This is a statement
about the primitive placed in the assembled path, not just its birth slab.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set

def Seen (s : Multiset Piece) (b : Primitive) : Prop := ∃ t : Placement, (t,b) ∈ s
def SeenRod (s : Multiset Piece) (P : Port) : Prop := ∃ x y, Seen s (.rod P x y)

private def Checks (s : Multiset Piece) (f : Primitive → Prop) := ∀ b ∈ s, f b.2

private theorem checks_map {s : Multiset Piece} {f : Primitive → Prop} (t : Placement) :
    Checks (s.map (liftPiece t)) f ↔ Checks s f := by
  constructor
  · intro h a ha
    exact h (liftPiece t a) (Multiset.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact h a ha

private theorem checks_join {s t : Multiset Piece} {f : Primitive → Prop} :
    Checks (joinPieces s t) f ↔ Checks s f ∧ Checks t f := by
  have hadd (p q : Multiset Piece) : Checks (p+q) f ↔ Checks p f ∧ Checks q f := by
    simp only [Checks,Multiset.mem_add,or_imp,forall_and]
  rw [joinPieces,hadd,checks_map,checks_map]

private theorem checks_reverse {s : Multiset Piece} {f : Primitive → Prop} :
    Checks (reversePieces s) f ↔ Checks s f := checks_map _

private theorem checks_bend {A B : Port} {e : Bend A B} {f : Primitive → Prop} :
    Checks (bendPiece e) f ↔ f (.bend e) := by simp [Checks,bendPiece]

def Sweep.AllParts {L : Port → Port → Type} (leg : ∀ {A B}, L A B → Prop)
    (bend : ∀ {A B : Port}, Bend A B → Prop) {A B} : Sweep L A B → Prop
  | .one l => leg l
  | .three a r m l b => a.AllParts leg bend ∧ bend r ∧ m.AllParts leg bend ∧
      bend l ∧ b.AllParts leg bend

private theorem all_pieces {L : Port → Port → Type}
    (draw : ∀ {A B}, L A B → ℝ → ℝ → Multiset Piece)
    (leg : ∀ {A B}, L A B → Prop) (f : Primitive → Prop)
    (h : ∀ {A B} (l : L A B) x y, Checks (draw l x y) f ↔ leg l)
    {A B} (l : Sweep L A B) (x y : ℝ) :
    Checks (l.pieces draw x y) f ↔ l.AllParts leg (fun e ↦ f (.bend e)) := by
  induction l generalizing x y with
  | one l => exact h l x y
  | three a r m l c ha hm hc =>
    simp only [Sweep.pieces,checks_join,checks_reverse,checks_bend,ha,hm,hc,Sweep.AllParts,and_assoc]

private theorem parts_subst {L J : Port → Port → Type} (p q : Port)
    (F : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    {leg : ∀ {A B}, L A B → Prop} {old : ∀ {A B : Port}, Bend A B → Prop}
    {newleg : ∀ {A B}, J A B → Prop} {newbend : ∀ {A B : Port}, Bend A B → Prop}
    (hf : ∀ {A B} (l : L A B), leg l → (F l).AllParts newleg newbend)
    (hp : ∀ {A B : Port} (e : Bend A B), old e → newbend (e.pull p))
    (hq : ∀ {A B : Port} (e : Bend A B), old e → newbend (e.pull q))
    {A B} (t : Sweep L A B) (ht : t.AllParts leg old) :
    (t.subst p q F).AllParts newleg newbend := by
  induction t with
  | one l => exact hf l ht
  | three a r m l c ha hm hc => exact ⟨ha ht.1,hq r ht.2.1,hm ht.2.2.1,hp l ht.2.2.2.1,hc ht.2.2.2.2⟩

/-- Provenance at exactly one substitution. Inherited turn parameters are
unchanged. A newly created turn names the parent port on which it is placed. -/
inductive TurnStep (g : Regime) (k : ℕ) (parents : Multiset Piece) : Primitive → Prop
  | pullInner {A B} (e : Bend A B) (old : Seen parents (.bend e)) (j : ℕ)
      (hj : j ≤ 2*multiplicity g k) (right : Bool) :
      TurnStep g k parents (.bend (e.pull (label g k j (if right then 10 else -10))))
  | pullOuter {A B} (e : Bend A B) (old : Seen parents (.bend e)) (right : Bool) :
      TurnStep g k parents (.bend (e.pull (if right then label g k (lastIndex (multiplicity g k) 0) 10
        else label g k 0 (-10))))
  | innerRight (P : Port) (old : SeenRod parents P) (j : ℕ) (hj : j ≤ 2*multiplicity g k) :
      TurnStep g k parents (.bend (roundBend P (d (k+1)) 1 (4*radius g (k+1))
        (point g k j (-10)) (point g k j 0) (trackSigns (width g k) j) (flip (trackSigns (width g k) j) 0)))
  | innerLeft (P : Port) (old : SeenRod parents P) (j : ℕ) (hj : j ≤ 2*multiplicity g k) :
      TurnStep g k parents (.bend (roundBend P (c (k+1)) (-1) (4*radius g (k+1))
        (point g k j 0) (point g k j 10) (flip (trackSigns (width g k) j) 0) (trackSigns (width g k) j)))
  | outerRight (P : Port) (old : SeenRod parents P) (j : ℕ)
      (hj : j < 2*multiplicity g k) (even : j%2=0) :
      TurnStep g k parents (.bend (roundBend P (b (k+1)) 1 (4*radius g (k+1))
        (point g k j 10) (point g k (j+1) 10) (trackSigns (width g k) j) (trackSigns (width g k) (j+1))))
  | outerLeft (P : Port) (old : SeenRod parents P) (j : ℕ)
      (hj : j < 2*multiplicity g k) (odd : j%2=1) :
      TurnStep g k parents (.bend (roundBend P (a (k+1)) (-1) (4*radius g (k+1))
        (point g k j (-10)) (point g k (j+1) (-10)) (trackSigns (width g k) j) (trackSigns (width g k) (j+1))))

private def known (s : Multiset Piece) : Primitive → Prop
  | .rod P _ _ => SeenRod s P
  | .bend e => Seen s (.bend e)

private def stepCase (g : Regime) (k : ℕ) (s : Multiset Piece) : Primitive → Prop
  | .rod _ _ _ => True
  | .bend e => TurnStep g k s (.bend e)

private abbrev knownInner (s : Multiset Piece) {A B} (l : Inner A B) :=
  l.AllParts (fun {A _} _ ↦ SeenRod s A) (fun e ↦ Seen s (.bend e))

private abbrev stepInner (g : Regime) (k : ℕ) (s : Multiset Piece) {A B} (l : Inner A B) :=
  l.AllParts (fun _ ↦ True) (fun e ↦ TurnStep g k s (.bend e))

private theorem known_ends {s : Multiset Piece} {A B} (l : Inner A B) (hl : knownInner s l) :
    SeenRod s A ∧ SeenRod s B := by
  induction l with
  | one r => cases r; exact ⟨hl,hl⟩
  | three f r m t b hf _ hb => exact ⟨(hf hl.1).1,(hb hl.2.2.2.2).2⟩

private theorem step_inner (g : Regime) (k j : ℕ) (hj : j ≤ 2*multiplicity g k)
    {s : Multiset Piece} {A B} (l : Inner A B) (hl : knownInner s l) :
    stepInner g k s (innerPass g k j l) := by
  apply parts_subst _ _ _ _ _ _ l hl
  · intro A B t ht
    cases t
    exact ⟨trivial,.innerRight _ ht j hj,trivial,.innerLeft _ ht j hj,trivial⟩
  · exact fun e he ↦ .pullInner e he j hj false
  · exact fun e he ↦ .pullInner e he j hj true

private theorem step_snake (g : Regime) (k m j : ℕ) (hj : j+2*m ≤ 2*multiplicity g k)
    (even : j%2=0) {s : Multiset Piece} {A B} (l : Inner A B) (hl : knownInner s l) :
    (snakePass g k l m j).AllParts (stepInner g k s) (fun e ↦ TurnStep g k s (.bend e)) := by
  obtain ⟨ha,hb⟩ := known_ends l hl
  induction m generalizing j with
  | zero => exact step_inner g k j (by omega) l hl
  | succ m ih => exact ⟨step_inner g k j (by omega) l hl,
      .outerRight _ hb j (by omega) even,step_inner g k (j+1) (by omega) l hl,
      .outerLeft _ ha (j+1) (by omega) (by omega),ih (j+2) (by omega) (by omega)⟩

/-- Classify every actual child bend window, with exact equality of its full
parametrized family and a witnessed occurrence in the parent stage. -/
theorem stage_bend_step (g : Regime) (k : ℕ) {A B : Port} (e : Bend A B)
    (window : Placement) (hw : (window,.bend e) ∈ stagePieces g (k+1)) :
    TurnStep g k (stagePieces g k) (.bend e) := by
  let s := stagePieces g k
  have h : Checks s (known s) := by
    rintro ⟨t,p⟩ hp
    cases p with
    | rod P x y => exact ⟨x,y,t,hp⟩
    | bend e => exact ⟨t,hp⟩
  have hold {A B} (l : Inner A B) x y :
      Checks (l.pieces rodPiece x y) (known s) ↔ knownInner s l :=
    all_pieces rodPiece _ (known s) (by rintro _ _ ⟨P⟩ x y; simp [Checks,rodPiece,known]) l x y
  have hParent := (all_pieces _ _ (known s) hold (stages g k).itinerary 0 1).mp h
  have hChild : (stages g (k+1)).itinerary.AllParts (stepInner g k s) (fun e ↦ TurnStep g k s (.bend e)) :=
    parts_subst _ _ _ (fun l hl ↦ step_snake g k _ 0 (by omega) rfl l hl)
      (fun e he ↦ .pullOuter e he false) (fun e he ↦ .pullOuter e he true) _ hParent
  have hnew {A B} (l : Inner A B) x y :
      Checks (l.pieces rodPiece x y) (stepCase g k s) ↔ stepInner g k s l :=
    all_pieces rodPiece _ _ (by rintro _ _ ⟨P⟩ x y; simp [Checks,rodPiece,stepCase]) l x y
  exact ((all_pieces _ _ _ hnew _ 0 1).mpr hChild) _ hw

end Shortcut.Tube
