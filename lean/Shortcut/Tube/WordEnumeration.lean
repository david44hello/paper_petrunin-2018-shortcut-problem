/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Addresses
public import Shortcut.Tube.RodSeparation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-! # Exact enumeration of all horizontal rod occurrences

Projecting a placed primitive to its port deletes bends and forgets the
placement, preserving multiplicity. Substitution then expands each parent
occurrence once for each pair consisting of a cell and a lane.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- The finite set of all addresses, also for a variable branching schedule. -/
def allAddresses (g : Regime) : (k : ℕ) → Finset (Address g k)
  | 0 => {()}
  | k+1 => (allAddresses g k).product ((Finset.univ : Finset (StageCell g k)).product
      (Finset.univ : Finset Lane))

@[simp] theorem mem_allAddresses (g : Regime) (k : ℕ) (a : Address g k) : a ∈ allAddresses g k := by
  induction k with
  | zero => exact Finset.mem_singleton.mpr (Subsingleton.elim (α := Unit) _ _)
  | succ k ih =>
    obtain ⟨p,j,l⟩ := a
    exact Finset.mem_product.mpr ⟨ih p,Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩

private def word {L : Port → Port → Type} (f : ∀ {A B}, L A B → Multiset Port)
    {A B} : Sweep L A B → Multiset Port
  | .one l => f l
  | .three a _ b _ c => word f a + word f b + word f c

private def rodPort : {A B : Port} → Rod A B → Multiset Port
  | _,_,.line P => {P}

private abbrev innerWord {A B} (l : Inner A B) := word rodPort l
private abbrev outerWord {A B} (l : Outer A B) := word (fun l => innerWord l) l

private theorem join_emit (s t : Multiset Piece) :
    (joinPieces s t).bind portsOf = s.bind portsOf + t.bind portsOf := by
  simp only [joinPieces, Multiset.add_bind, Multiset.bind_map]
  rfl

private theorem reverse_emit (s : Multiset Piece) :
    (reversePieces s).bind portsOf = s.bind portsOf := by
  rw [reversePieces,Multiset.bind_map]
  rfl

private theorem bend_emit {A B} (e : Bend A B) : (bendPiece e).bind portsOf = 0 := by
  simp [bendPiece,portsOf,Primitive.emit]

private theorem pieces_emit {L : Port → Port → Type}
    (leaf : ∀ {A B}, L A B → ℝ → ℝ → Multiset Piece) (f : ∀ {A B}, L A B → Multiset Port)
    (hf : ∀ {A B} (l : L A B) x y, (leaf l x y).bind portsOf = f l)
    {A B} (w : Sweep L A B) (x y : ℝ) : (w.pieces leaf x y).bind portsOf = word f w := by
  induction w generalizing x y with
  | one l => exact hf l x y
  | three a r b l c ha hb hc =>
    simp only [Sweep.pieces,join_emit,bend_emit,reverse_emit,add_zero,ha,hb,hc,word]

private theorem windows_word (g : Regime) (k : ℕ) :
    windowPorts g k = outerWord (stages g k).itinerary := by
  apply pieces_emit (Sweep.pieces rodPiece) (fun l => innerWord l)
  intro A B l
  apply pieces_emit rodPiece rodPort
  intro A B rod x y
  cases rod
  simp [rodPiece,rodPort,portsOf,Primitive.emit]

private theorem subst_word {L J : Port → Port → Type}
    (p q : Port) (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    (f : ∀ {A B}, L A B → Multiset Port) (g : ∀ {A B}, J A B → Multiset Port)
    (expand : Port → Multiset Port)
    (h : ∀ {A B} (l : L A B), word g (lift l) = (f l).bind expand)
    {A B} (w : Sweep L A B) :
    word g (w.subst p q lift) = (word f w).bind expand := by
  induction w with
  | one l => exact h l
  | three a r b l c ha hb hc =>
    simp only [word,Sweep.subst,Multiset.add_bind,ha,hb,hc]

private def lanes (g : Regime) (k j : ℕ) (P : Port) : Multiset Port :=
  ∑ l : Lane, {P.comp (l.port g k j)}

private theorem pass_word (g : Regime) (k j : ℕ) {A B} (l : Inner A B) :
    innerWord (innerPass g k j l) = (innerWord l).bind (lanes g k j) := by
  apply subst_word _ _ _ rodPort rodPort
  intro A B rod
  cases rod
  have all : (Finset.univ : Finset Lane) = {.left,.middle,.right} := by ext l; cases l <;> simp
  simp [tripling,word,rodPort,lanes,all,Lane.port,Lane.signs,Lane.offset,label]
  exact Multiset.cons_swap ..

private def cellWord (g : Regime) (k start n : ℕ) (P : Port) : Multiset Port :=
  ∑ i ∈ Finset.range n, lanes g k (start+i) P

private theorem cellWord_succ (g : Regime) (k j n : ℕ) (P : Port) :
    cellWord g k j (n+1) P = lanes g k j P + cellWord g k (j+1) n P := by
  simp only [cellWord, Finset.sum_range_succ', Nat.add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show j+(i+1)=j+1+i by omega]

private theorem snake_word (g : Regime) (k : ℕ) {A B} (l : Inner A B) (m j : ℕ) :
    outerWord (snakePass g k l m j) = (innerWord l).bind (cellWord g k j (2*m+1)) := by
  induction m generalizing j with
  | zero =>
    change innerWord (innerPass g k j l) = (innerWord l).bind (cellWord g k j 1)
    have one : cellWord g k j 1 = lanes g k j := by funext P; simp [cellWord]
    rw [one,pass_word]
  | succ m ih =>
    have step : cellWord g k j (2*(m+1)+1) = fun P =>
        lanes g k j P + (lanes g k (j+1) P + cellWord g k (j+2) (2*m+1) P) := by
      funext P
      rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,cellWord_succ g k j (2*m+1+1),
        cellWord_succ g k (j+1) (2*m+1)]
    change innerWord (innerPass g k j l) + innerWord (innerPass g k (j+1) l) +
      outerWord (snakePass g k l m (j+2)) = _
    rw [pass_word,pass_word,ih,step]
    simp only [Multiset.bind_add,add_assoc]

private theorem window_succ (g : Regime) (k : ℕ) :
    windowPorts g (k+1) = (windowPorts g k).bind (cellWord g k 0 (2*multiplicity g k+1)) := by
  rw [windows_word,windows_word]
  apply subst_word _ _ _ (fun l => innerWord l) (fun l => innerWord l)
  exact fun l => snake_word g k l _ _

private theorem sum_singletons {A B : Type*} (T : Finset A) (f : A → B) :
    (∑ a ∈ T, ({f a} : Multiset B)) = T.val.map f := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => simp [ha,ih,Multiset.singleton_add]

private theorem map_bind_sum {A B D : Type*} (T : Finset A) (f : A → B) (h : B → Multiset D) :
    (T.val.map f).bind h = ∑ a ∈ T, h (f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => simp [ha,ih]

/-- Equality of multisets, including all window multiplicities and arbitrary
orientations of the inherited sweeps. -/
theorem windowPorts_eq_addresses (g : Regime) (k : ℕ) :
    windowPorts g k = (allAddresses g k).val.map (addressPort g k) := by
  induction k with
  | zero =>
    rw [windows_word]
    change ({basePort} : Multiset Port) = ({()} : Multiset Unit).map (fun _ => basePort)
    rw [Multiset.map_singleton]
  | succ k ih =>
    rw [window_succ,ih,map_bind_sum,← sum_singletons]
    let w (a : Address g k × StageCell g k × Lane) : Multiset Port :=
      {(addressPort g k a.1).comp (a.2.2.port g k a.2.1)}
    let cells : Finset (StageCell g k) := Finset.univ
    let allLanes : Finset Lane := Finset.univ
    refine Eq.trans ?_ (Finset.sum_product (allAddresses g k) (cells.product allLanes) w).symm
    apply Finset.sum_congr rfl
    intro p _
    refine Eq.trans ?_ (Finset.sum_product cells allLanes (fun a => w (p,a))).symm
    change cellWord g k 0 (2*multiplicity g k+1) (addressPort g k p) =
      ∑ j : StageCell g k, lanes g k j (addressPort g k p)
    simpa only [cellWord, Nat.zero_add] using
      (Fin.sum_univ_eq_sum_range (fun j => lanes g k j (addressPort g k p)) (2*multiplicity g k+1)).symm

theorem windowPorts_nodup (g : Regime) (k : ℕ) : (windowPorts g k).Nodup := by
  rw [windowPorts_eq_addresses,Multiset.nodup_map_iff_of_injective (addressPort_injective g k)]
  exact (allAddresses g k).nodup

theorem mem_windowPorts_iff (g : Regime) (k : ℕ) (P : Port) :
    P ∈ windowPorts g k ↔ ∃ a : Address g k, addressPort g k a = P := by
  rw [windowPorts_eq_addresses]
  simp

theorem windowPorts_rod_gap (g : Regime) (k : ℕ) {P Q : Port}
    (hP : P ∈ windowPorts g k) (hQ : Q ∈ windowPorts g k) (ne : P ≠ Q)
    (x y : ℝ) (v w : Space 2) :
    10*radius g k-‖v‖-‖w‖ ≤ dist (xyz (x,P v)) (xyz (y,Q w)) := by
  obtain ⟨a,rfl⟩ := (mem_windowPorts_iff g k P).mp hP
  obtain ⟨b,rfl⟩ := (mem_windowPorts_iff g k Q).mp hQ
  exact address_rod_gap g k (fun e : a = b => ne (congrArg (addressPort g k) e)) x y v w

/-- The rod/rod branch of the short-chord lemma, with both geometric and
occurrence-count hypotheses discharged on the constructed stages. -/
theorem horizontal_shortChord (g : Regime) (k : ℕ)
    {a b : Placement} {P Q : Port} {x y x' y' : ℝ}
    (ha : (a,.rod P x y) ∈ stagePieces g k) (hb : (b,.rod Q x' y') ∈ stagePieces g k)
    (i j : I) (v w : Space 2) (hv : ‖v‖ ≤ radius g k) (hw : ‖w‖ ≤ radius g k)
    (h : dist (stagePath g k v (a.time i)) (stagePath g k w (b.time j)) < 5*radius g k)
    {t : I} (ht : t ∈ uIcc (a.time i) (b.time j)) :
    |stagePath g k 0 t 0 - stagePath g k v (a.time i) 0| < 5*radius g k :=
  horizontal_shortChord_of_port_gaps g k (windowPorts_nodup g k)
    (fun _ hP _ hQ ne => windowPorts_rod_gap g k hP hQ ne) ha hb i j v w hv hw h ht

end Shortcut.Tube
