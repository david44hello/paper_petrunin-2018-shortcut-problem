/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Separation
public import Shortcut.Tube.MixedContacts
public import Shortcut.Tube.BendSlabs
public import Shortcut.Tube.RodSeparation

/-! # Birth templates of the actual inherited bends -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- Disks of radius 7s/2 at different times on an axis-aligned grid turn
cannot intersect. The only frame input is the routing's actual flip. -/
theorem grid_turn_injective (P : Port) (hP : Isometry P) (plane side s : ℝ) (hs : 0<s)
    (p q : Space 2) (i : Fin 2) (f : Signs) (hside : side^2=1)
    (hD : 8*s < ‖q-p‖) (hz : ∀ j ≠ i, p j=q j) :
    InjOn (fun z : I × Space 2 => (roundBend P plane side (4*s) p q f (flip f i)).run z.2 z.1)
      (univ ×ˢ Metric.closedBall 0 (7*s/2)) := by
  have hn : p ≠ q := by rintro rfl; simp at hD; linarith
  let e := ‖q-p‖⁻¹ • (q-p)
  have he : ‖e‖ = 1 := by simp [e,norm_smul,sub_ne_zero.mpr (Ne.symm hn)]
  have href := reflect_axis f i e he (fun j hj => by simp [e,PiLp.sub_apply,hz j hj])
  apply (roundBend_injective P hP _ _ _ _ _ _ _ hside hn (by linarith) href).mono
  intro z hz
  refine ⟨trivial,?_⟩
  have := Metric.mem_closedBall.mp hz.2
  rw [Metric.mem_ball]
  linarith

/-- Reconstruction of a bend of the assembled stage from one explicit grid
connector and the later transported normal offsets. -/
structure BendOrigin {A B : Port} (g : Regime) (k : ℕ) (e : Bend A B) where
  step : ℕ
  le_stage : step+1 ≤ k
  plane : TurnPlane
  parent : Port
  parent_iso : Isometry parent
  startSite : Space 2
  endSite : Space 2
  axis : Fin 2
  signs : Signs
  straight : ∀ j ≠ axis, startSite j = endSite j
  spacing : 8*radius g (step+1) < ‖endSite-startSite‖
  offset : Port
  offset_iso : Isometry offset
  fits : ∀ v, ‖v‖ ≤ 7*radius g k/2 → ‖offset v‖ ≤ 7*radius g (step+1)/2
  model : ∀ v t, e.run v t =
    (roundBend parent (plane.atLevel (step+1)) plane.side (4*radius g (step+1))
      startSite endSite signs (flip signs axis)).run (offset v) t

namespace BendOrigin

theorem injective {A B : Port} {g : Regime} {k : ℕ} {e : Bend A B} (O : BendOrigin g k e) :
    InjOn (fun z : I × Space 2 => e.run z.2 z.1) (univ ×ˢ Metric.closedBall 0 (7*radius g k/2)) := by
  rintro ⟨s,v⟩ hv ⟨t,w⟩ hw h
  change e.run v s = e.run w t at h
  rw [O.model,O.model] at h
  have rhs := grid_turn_injective O.parent O.parent_iso (O.plane.atLevel (O.step+1)) O.plane.side _ (radius_pos g (O.step+1))
    O.startSite O.endSite O.axis O.signs (by cases O.plane <;> norm_num [TurnPlane.side]) O.spacing O.straight
  have eqp := rhs (x₁:=(s,O.offset v)) (x₂:=(t,O.offset w))
    ⟨trivial,by simpa using O.fits v (by simpa using hv.2)⟩
    ⟨trivial,by simpa using O.fits w (by simpa using hw.2)⟩ h
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj eqp
  exact Prod.ext he₁ (O.offset_iso.injective he₂)

private def pull {A B : Port} {g : Regime} {k : ℕ} {e : Bend A B} (O : BendOrigin g k e)
    (P : Port) (hP : Isometry P) (hfit : ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖P v‖ ≤ 7*radius g k/2) :
    BendOrigin g (k+1) (e.pull P) where
  step := O.step
  le_stage := O.le_stage.trans (Nat.le_succ _)
  plane := O.plane
  parent := O.parent
  parent_iso := O.parent_iso
  startSite := O.startSite
  endSite := O.endSite
  axis := O.axis
  signs := O.signs
  straight := O.straight
  spacing := O.spacing
  offset := O.offset.comp P
  offset_iso := O.offset_iso.comp hP
  fits v hv := O.fits (P v) (hfit v hv)
  model v t := O.model (P v) t

private def fresh (g : Regime) (k : ℕ) (pl : TurnPlane) (P : Port) (hP : Isometry P)
    (p q : Space 2) (i : Fin 2) (f : Signs)
    (hh : ∀ j ≠ i, p j=q j) (hd : 8*radius g (k+1) < ‖q-p‖) :
    BendOrigin g (k+1) (roundBend P (pl.atLevel (k+1)) pl.side (4*radius g (k+1)) p q f (flip f i)) where
  step := k
  le_stage := le_rfl
  plane := pl
  parent := P
  parent_iso := hP
  startSite := p
  endSite := q
  axis := i
  signs := f
  straight := hh
  spacing := hd
  offset := ContinuousMap.id _
  offset_iso := isometry_id
  fits _ h := h
  model _ _ := rfl

private lemma inner_sites (g : Regime) (k j : ℕ) (a b : ℝ) (hab : |a-b|=10) :
    (∀ i : Fin 2, i ≠ 0 → point g k j a i = point g k j b i) ∧
      8*radius g (k+1) < ‖point g k j b-point g k j a‖ := by
  constructor
  · intro i hi
    fin_cases i
    · contradiction
    · rfl
  · rw [← dist_eq_norm,dist_comm]; change _ < dist (gridPoint ..) (gridPoint ..)
    rw [gridPoint_same _ (radius_pos ..).le,hab]
    linarith [radius_pos g (k+1)]

private lemma outer_sites (g : Regime) (k j : ℕ) (a : ℝ) :
    (∀ i : Fin 2, i ≠ Shortcut.Tube.axis (snake (width g k) j) (snake (width g k) (j+1)) →
      point g k j a i = point g k (j+1) a i) ∧
      8*radius g (k+1) < ‖point g k (j+1) a-point g k j a‖ := by
  have he := snake_next (width_pos g k) j
  constructor
  · intro i hi
    unfold Shortcut.Tube.axis at hi
    split at hi
    · fin_cases i <;> simp_all [point,gridPoint]
    · have h : (snake (width g k) j).2 = (snake (width g k) (j+1)).2 := by
        rcases he with h|h|h|h <;> omega
      fin_cases i <;> simp_all [point,gridPoint]
  · rw [← dist_eq_norm,dist_comm]
    rw [show dist (point g k j a) (point g k (j+1) a) = 40*radius g (k+1) from
      gridPoint_edge he _ (radius_pos ..).le _]
    linarith [radius_pos g (k+1)]

end BendOrigin

/-- Every primitive bend, with normalized entry and exit ports for substitution. -/
def Sweep.HasOrigins {J : Port → Port → Type} (g : Regime) (k : ℕ)
    (leaf : ∀ {A B}, J A B → Prop) {A B} : Sweep J A B → Prop
  | .one l => Isometry A ∧ Isometry B ∧ leaf l
  | .three a r b l c => a.HasOrigins g k leaf ∧ Nonempty (BendOrigin g k r) ∧ b.HasOrigins g k leaf ∧
      Nonempty (BendOrigin g k l) ∧ c.HasOrigins g k leaf

private lemma origin_ends {g : Regime} {k : ℕ} {J : Port → Port → Type} {leaf : ∀ {A B}, J A B → Prop}
    {A B} {t : Sweep J A B} (h : t.HasOrigins g k leaf) : Isometry A ∧ Isometry B := by
  induction t with
  | one l => exact ⟨h.1,h.2.1⟩
  | three a r b l c ha hb hc => exact ⟨(ha h.1).1,(hc h.2.2.2.2).2⟩

private def Fits (g : Regime) (k : ℕ) (P : Port) :=
  ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖P v‖ ≤ 7*radius g k/2

private lemma fitsLabel (g : Regime) (k j : ℕ) (off : ℝ) (hj : j < 2*multiplicity g k+1)
    (ho : |off| ≤ 10) : Fits g k (label g k j off) := by
  intro v hv
  have h := norm_add_le (point g k j off) (signedVec (trackSigns (width g k) j) v)
  rw [norm_signedVec] at h
  have hp : ‖point g k j off‖ < 36/100*radius g k := gridPoint_inside g k j hj ho
  change ‖point g k j off + _‖ ≤ _
  linarith [radius_pos g k,radius_contract g k]

private lemma origins_subst {g : Regime} {k : ℕ} {L J : Port → Port → Type} {A B} (e : Sweep L A B)
    (p q : Port) (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    {leaf : ∀ {A B}, L A B → Prop} {leaf' : ∀ {A B}, J A B → Prop}
    (hp : Isometry p) (hq : Isometry q) (fp : Fits g k p) (fq : Fits g k q)
    (ht : e.HasOrigins g k leaf)
    (hl : ∀ {A B} (l : L A B), Isometry A → Isometry B → leaf l → (lift l).HasOrigins g (k+1) leaf') :
    (e.subst p q lift).HasOrigins g (k+1) leaf' := by
  induction e with
  | one l => exact hl l ht.1 ht.2.1 ht.2.2
  | three a r b l c ha hb hc =>
    obtain ⟨h₁,⟨h₂⟩,h₃,⟨h₄⟩,h₅⟩ := ht
    exact ⟨ha h₁,⟨h₂.pull q hq fq⟩,hb h₃,⟨h₄.pull p hp fp⟩,hc h₅⟩

abbrev InnerOrigins (g : Regime) (k : ℕ) {A B} (l : Inner A B) :=
  l.HasOrigins g k (fun _ => True)

private lemma origins_pass (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1)
    {A B} (l : Inner A B) (hl : InnerOrigins g k l) : InnerOrigins g (k+1) (innerPass g k j l) := by
  apply origins_subst l (label g k j (-10)) (label g k j 10) (tripling g k j) (slot_isometry _ _) (slot_isometry _ _)
    (fitsLabel g k j _ hj (by norm_num)) (fitsLabel g k j _ hj (by norm_num)) hl
  intro A B r hA _ _
  cases r with
  | line =>
    let f := trackSigns (width g k) j
    have flip' : flip (flip f 0) 0 = f := by funext i; by_cases hi : i=0 <;> simp [flip,hi]
    have fresh₁ := BendOrigin.fresh g k TurnPlane.innerRight _ hA _ _ 0 f
      (BendOrigin.inner_sites g k j (-10) 0 (by norm_num)).1
      (BendOrigin.inner_sites g k j (-10) 0 (by norm_num)).2
    have fresh₂ := BendOrigin.fresh g k TurnPlane.innerLeft _ hA _ _ 0 (flip f 0)
      (BendOrigin.inner_sites g k j 0 10 (by norm_num)).1
      (BendOrigin.inner_sites g k j 0 10 (by norm_num)).2
    rw [flip'] at fresh₂
    refine ⟨⟨hA.comp (slot_isometry _ _),hA.comp (slot_isometry _ _),trivial⟩,⟨fresh₁⟩,
      ⟨hA.comp (slot_isometry _ _),hA.comp (slot_isometry _ _),trivial⟩,⟨fresh₂⟩,
      ⟨hA.comp (slot_isometry _ _),hA.comp (slot_isometry _ _),trivial⟩⟩

private lemma origins_snake (g : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : InnerOrigins g k l)
    (m j : ℕ) (hj : j+2*m < 2*multiplicity g k+1) :
    (snakePass g k l m j).HasOrigins g (k+1) (InnerOrigins g (k+1)) := by
  have he := origin_ends hl
  induction m generalizing j with
  | zero =>
    have hi := origins_pass g k j (by omega) l hl
    exact ⟨(origin_ends hi).1,(origin_ends hi).2,hi⟩
  | succ m ih =>
    have h₁ := origins_pass g k j (by omega) l hl
    have h₂ := origins_pass g k (j+1) (by omega) l hl
    have e₁ := BendOrigin.fresh g k TurnPlane.outerRight B he.2 _ _ _ (trackSigns (width g k) j)
      (BendOrigin.outer_sites g k j 10).1 (BendOrigin.outer_sites g k j 10).2
    have e₂ := BendOrigin.fresh g k TurnPlane.outerLeft A he.1 _ _ _ (trackSigns (width g k) (j+1))
      (BendOrigin.outer_sites g k (j+1) (-10)).1 (BendOrigin.outer_sites g k (j+1) (-10)).2
    exact ⟨⟨(origin_ends h₁).1,(origin_ends h₁).2,h₁⟩,⟨e₁⟩,⟨(origin_ends h₂).1,(origin_ends h₂).2,h₂⟩,
      ⟨e₂⟩,ih _ (by omega)⟩

theorem stages_bend_origins (g : Regime) (k : ℕ) :
    (stages g k).itinerary.HasOrigins g k (InnerOrigins g k) := by
  induction k with
  | zero =>
    have h : Isometry basePort := Isometry.of_dist_eq (by intro x y; simp [basePort])
    exact ⟨h,h,h,h,trivial⟩
  | succ k ih =>
    apply origins_subst (stages g k).itinerary (label g k 0 (-10))
      (label g k (lastIndex (multiplicity g k) 0) 10) (fun l => snakePass g k l (multiplicity g k) 0)
      (slot_isometry _ _) (slot_isometry _ _) (fitsLabel g k 0 _ (by omega) (by norm_num))
      (fitsLabel g k _ _ (by rw [lastIndex_eq]; omega) (by norm_num)) ih
    exact fun l _ _ hl => origins_snake g k l hl (multiplicity g k) 0 (by omega)

private def OriginOK (g : Regime) (k : ℕ) : Primitive → Prop
  | .rod .. => True
  | .bend e => Nonempty (BendOrigin g k e)

private def GoodPieces (g : Regime) (k : ℕ) (ps : Multiset Piece) :=
  ∀ a ∈ ps, OriginOK g k a.2

private lemma good_join {g : Regime} {k : ℕ} {s t : Multiset Piece}
    (hs : GoodPieces g k s) (ht : GoodPieces g k t) : GoodPieces g k (joinPieces s t) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with h|h <;> obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  · exact hs b hb
  · exact ht b hb

private lemma good_bend {g : Regime} {k : ℕ} {A B} {e : Bend A B} (h : Nonempty (BendOrigin g k e)) :
    GoodPieces g k (bendPiece e) := by
  rintro p hp
  obtain rfl := Multiset.mem_singleton.mp hp
  exact h

private theorem good_pieces {g : Regime} {k : ℕ} {J : Port → Port → Type}
    (leaf : ∀ {A B}, J A B → ℝ → ℝ → Multiset Piece) {ok : ∀ {A B}, J A B → Prop}
    (hl : ∀ {A B} (l : J A B), ok l → ∀ x y, GoodPieces g k (leaf l x y))
    {A B} (s : Sweep J A B) (hs : s.HasOrigins g k ok) (x y : ℝ) :
    GoodPieces g k (s.pieces leaf x y) := by
  induction s generalizing x y with
  | one l => exact hl l hs.2.2 _ _
  | three a r b l c ha hb hc =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
    apply good_join (good_join (good_join (good_join (ha h₁ _ _) (good_bend h₂)) ?_) (good_bend h₄)) (hc h₅ _ _)
    intro a ha
    obtain ⟨b,hb',rfl⟩ := Multiset.mem_map.mp ha
    exact hb h₃ _ _ b hb'

/-- An explicit birth certificate for any bend occurrence in the fully
assembled chronological list. -/
theorem stage_piece_bend_origin (g : Regime) (k : ℕ) {a : Placement} {A B} {e : Bend A B}
    (h : (a,.bend e) ∈ stagePieces g k) : Nonempty (BendOrigin g k e) := by
  have ht := good_pieces (Sweep.pieces rodPiece) (g:=g) (k:=k) (ok:=InnerOrigins g k)
    (fun l hl => good_pieces rodPiece (ok:=fun _ => True) (fun r _ x y => by
      cases r
      rintro p hp
      obtain rfl := Multiset.mem_singleton.mp hp
      trivial) l hl) _ (stages_bend_origins g k) 0 1
  exact ht _ h

/-- Within each *actual* bend occurrence, a collision in the enlarged disks
determines both local time and offset, including all inherited copies. -/
theorem stage_bend_joint_injective (g : Regime) (k : ℕ) {a : Placement} {A B} {e : Bend A B}
    (h : (a,.bend e) ∈ stagePieces g k) :
    InjOn (fun z : I × Space 2 => stagePath g k z.2 (a.time z.1)) (univ ×ˢ Metric.closedBall 0 (7*radius g k/2)) := by
  obtain ⟨O⟩ := stage_piece_bend_origin g k h
  rintro ⟨s,v⟩ hs ⟨t,w⟩ ht he
  change stagePath g k v (a.time s) = stagePath g k w (a.time t) at he
  rw [stagePieces_run g k h,stagePieces_run g k h] at he
  exact O.injective (x₁:=(s,v)) (x₂:=(t,w)) hs ht (xyz_injective he)

def BendOrigin.tag {g : Regime} {k : ℕ} {A B : Port} {e : Bend A B} (O : BendOrigin g k e) :
    BendTag g k e where
  level := O.step+1
  plane := O.plane
  pos := Nat.zero_lt_succ _
  le_stage := O.le_stage
  station := by
    let turn := roundBend O.parent (O.plane.atLevel (O.step+1)) O.plane.side (4*radius g (O.step+1))
      O.startSite O.endSite O.signs (flip O.signs O.axis)
    have h : e.run 0 0 = turn.run (O.offset 0) 0 := O.model 0 0
    rw [(e.run 0).source,(turn.run (O.offset 0)).source] at h
    change e.station = turn.station
    exact congrArg Prod.fst h
  slab v hv t := by
    rw [O.model]
    exact roundBend_wide_slab O.parent (O.plane.atLevel (O.step+1)) O.plane.side (radius g (O.step+1)) (radius_pos ..) (by cases O.plane <;> norm_num [TurnPlane.side])
      _ _ _ _ _ (O.fits v hv) t

/-- Close samples in any two bend windows of an actual stage descend from the
same birth level and plane. Their individual turn times may be unrelated. -/
theorem stage_bends_close_same_birth (g : Regime) (k : ℕ)
    {a b : Placement} {A B C D} {e : Bend A B} {f : Bend C D}
    (he : (a,.bend e) ∈ stagePieces g k) (hf : (b,.bend f) ∈ stagePieces g k)
    {v w : Space 2} (hv : ‖v‖ ≤ 7*radius g k/2) (hw : ‖w‖ ≤ 7*radius g k/2)
    {i j : I} (h : dist (stagePath g k v (a.time i)) (stagePath g k w (b.time j)) ≤ 5*radius g k) :
    ∃ (E : BendOrigin g k e) (F : BendOrigin g k f), E.plane = F.plane ∧ E.step=F.step := by
  obtain ⟨E⟩ := stage_piece_bend_origin g k he
  obtain ⟨F⟩ := stage_piece_bend_origin g k hf
  rw [stagePieces_run g k he,stagePieces_run g k hf] at h
  have eqp := same_birth_of_close E.tag F.tag hv hw h
  obtain ⟨hp,hn⟩ := Prod.mk.inj eqp
  exact ⟨E,F,hp,Nat.succ.inj hn⟩

/-- On one bend window every intermediate time stays within twice the birth
slab half-width of the endpoint height. At a fresh bend this is 8 stage radii. -/
theorem stage_bend_window_height (g : Regime) (k : ℕ) {a : Placement} {A B : Port} {e : Bend A B}
    (ha : (a,.bend e) ∈ stagePieces g k) (O : BendOrigin g k e)
    (s t : I) {j : I} (hj : j ∈ uIcc (a.time s) (a.time t))
    (w : Space 2) (hw : ‖w‖ ≤ 7*radius g k/2) :
    |stagePath g k 0 j 0 - stagePath g k w (a.time t) 0| ≤ 8*radius g (O.step+1) := by
  obtain ⟨l,_,rfl⟩ := intermediate_value_uIcc (f:=a.time) a.cont.continuousOn hj
  rw [stagePieces_run g k ha,stagePieces_run g k ha]
  change |(e.run 0 l).1 - (e.run w t).1| ≤ _
  have h₁ := O.tag.slab 0 (by rw [norm_zero]; linarith [radius_pos g k]) l
  have h₂ := O.tag.slab w hw t
  change |(e.run 0 l).1 - O.plane.atLevel (O.step+1)| ≤ 4*radius g (O.step+1) at h₁
  change |(e.run w t).1 - O.plane.atLevel (O.step+1)| ≤ 4*radius g (O.step+1) at h₂
  rw [abs_le] at *
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end Shortcut.Tube
