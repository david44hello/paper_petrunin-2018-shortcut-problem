/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedVisitAddresses
import all Shortcut.Tube.MixedVisits
import all Shortcut.Tube.Construction

/-! # The unpaired passing cells and the two incident outer rods -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

private abbrev Central {A B : Port} (l : Inner A B) :=
  l.Check (fun _ ↦ True) (3/10 ≤ ·) (· ≤ 7/10)

private theorem central_pass (g : Regime) (k j : ℕ) {A B : Port} (l : Inner A B) (h : Central l) :
    Central (innerPass g k j l) := by
  obtain ⟨_,_,_,hc,hc',_,_,hd',hd,_,_,_⟩ := planes_order k
  have hs := radius_pos g (k+1)
  apply l.check_subst _ _ _ h (fun _ h ↦ h) (fun _ h ↦ h)
  intro A B t _
  cases t
  exact ⟨trivial,by change d (k+1)-1*(4*_) ≤ _; linarith,trivial,
    by change _ ≤ c (k+1)-(-1)*(4*_); linarith,trivial⟩

private theorem stage_central (g : Regime) (k : ℕ) :
    (stages g k).itinerary.Check Central (fun _ ↦ True) (fun _ ↦ True) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    apply Sweep.check_subst _ _ _ _ ih (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    intro A B l hl
    suffices ∀ m j, (snakePass g k l m j).Check Central (fun _ ↦ True) (fun _ ↦ True) from this _ _
    intro m j
    induction m generalizing j with
    | zero => exact central_pass g k j l hl
    | succ m ih => exact ⟨central_pass g k j l hl,trivial,central_pass g k (j+1) l hl,trivial,ih _⟩

abbrev leftCut (g : Regime) (k : ℕ) := a (k+1)+4*radius g (k+1)
abbrev rightCut (g : Regime) (k : ℕ) := b (k+1)-4*radius g (k+1)

private theorem cut_order (g : Regime) (k : ℕ) :
    leftCut g k ≤ 3/10 ∧ 7/10 ≤ rightCut g k := by
  obtain ⟨h,_,_,_⟩ := margins g (k+1)
  have ho := (planes_order (k+1)).2.2.1
  have hs := radius_pos g (k+2)
  dsimp [leftCut,rightCut,b]
  constructor <;> linarith

private theorem central_cut {A B : Port} (l : Inner A B) (hl : Central l) (g : Regime) (k : ℕ)
    (x y : ℝ) {r : Rail} (hr : r ∈ innerRails l x y) :
    (r.lo < leftCut g k → x < leftCut g k) ∧ (rightCut g k < r.hi → rightCut g k < y) := by
  obtain ⟨ha,hb⟩ := cut_order g k
  induction l generalizing x y with
  | one rod =>
    cases rod; simp only [innerRails,List.mem_singleton] at hr; subst r; exact ⟨id,id⟩
  | three a R m L b h1 h2 h3 =>
    obtain ⟨h1',hR,h2',hL,h3'⟩ := hl
    simp only [innerRails,List.mem_append,List.mem_reverse] at hr
    rcases hr with (h|h)|h
    · obtain ⟨hlo,hhi⟩ := h1 h1' x _ h
      exact ⟨hlo, fun he ↦ False.elim ((hhi he).not_ge (le_trans hR hb))⟩
    · obtain ⟨hlo,hhi⟩ := h2 h2' _ _ h
      exact ⟨fun he ↦ False.elim ((hlo he).not_ge (le_trans ha hL)),
        fun he ↦ False.elim ((hhi he).not_ge (le_trans hR hb))⟩
    · obtain ⟨hlo,hhi⟩ := h3 h3' _ y h
      exact ⟨fun he ↦ False.elim ((hlo he).not_ge (le_trans ha hL)),hhi⟩

private theorem snake_extreme (g : Regime) (k m j : ℕ) {A B : Port} (l : Inner A B) (hl : Central l)
    (X Y x y : ℝ) {r : Rail} (hr : r ∈ outerRails (snakePass g k l m j) x y) :
    (r.lo < leftCut g k → x < leftCut g k ∧
      ∃ p ∈ innerRails l X Y, r.port = p.port.comp (label g k j (-10))) ∧
    (rightCut g k < r.hi → rightCut g k < y ∧
      ∃ p ∈ innerRails l X Y, r.port = p.port.comp (label g k (lastIndex m j) 10)) := by
  have one (i : ℕ) (x y : ℝ) (h : r ∈ innerRails (innerPass g k i l) x y) :
      (r.lo < leftCut g k → x < leftCut g k ∧ ∃ p ∈ innerRails l X Y, r.port = p.port.comp (label g k i (-10))) ∧
      (rightCut g k < r.hi → rightCut g k < y ∧ ∃ p ∈ innerRails l X Y, r.port = p.port.comp (label g k i 10)) := by
    have hh := central_cut _ (central_pass g k i l hl) g k x y h
    obtain ⟨p,hp,hc⟩ := innerRails_pass g k i l x y r h
    have hmem := List.mem_map_of_mem (f := Rail.port) hp
    rw [innerRails_ports l x y X Y] at hmem
    obtain ⟨q,hq,hqp⟩ := List.mem_map.mp hmem
    obtain ⟨_,hac,_,hdb,_⟩ := layout g k
    have hs := radius_pos g (k+1)
    constructor
    · intro he
      refine ⟨hh.1 he,q,hq,?_⟩
      rw [hqp]; dsimp [leftCut] at he
      rcases hc with ⟨hp,_,_⟩|⟨_,hp,_⟩|⟨_,hp,_⟩
      · exact hp
      · exfalso; linarith
      · exfalso; linarith
    · intro he
      refine ⟨hh.2 he,q,hq,?_⟩
      rw [hqp]; dsimp [rightCut] at he
      rcases hc with ⟨_,_,hp⟩|⟨_,_,hp⟩|⟨hp,_,_⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact hp
  induction m generalizing j x y with
  | zero => exact one j x y hr
  | succ m ih =>
    simp only [snakePass,outerRails,List.mem_append,List.mem_reverse] at hr
    rcases hr with (h|h)|h
    · obtain ⟨hl,hr⟩ := one _ _ _ h
      exact ⟨hl,fun he ↦ False.elim ((hr he).1.ne (by simp [rightCut,roundBend]))⟩
    · obtain ⟨hl,hr⟩ := one _ _ _ h
      exact ⟨fun he ↦ False.elim ((hl he).1.ne (by simp [leftCut,roundBend])),
        fun he ↦ False.elim ((hr he).1.ne (by simp [rightCut,roundBend]))⟩
    · obtain ⟨hl,hr⟩ := ih _ _ _ h
      exact ⟨fun he ↦ False.elim ((hl he).1.ne (by simp [leftCut,roundBend])),hr⟩

/-- Going strictly past an outer tangent station singles out the unique
unpaired *index*, not merely the side of its subcenter. -/
theorem stage_unpaired_rail (g : Regime) (k : ℕ) {r : Rail}
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) :
    (r.lo < leftCut g k → ∃ p ∈ outerRails (stages g k).itinerary 0 1,
      r.port = p.port.comp (label g k 0 (-10))) ∧
    (rightCut g k < r.hi → ∃ p ∈ outerRails (stages g k).itinerary 0 1,
      r.port = p.port.comp (label g k (2*multiplicity g k) 10)) := by
  have aux {A B} (t : Outer A B) (ht : t.Check Central (fun _ ↦ True) (fun _ ↦ True))
      (x y : ℝ) (hm : r ∈ outerRails (t.subst _ _ (fun l ↦ snakePass g k l (multiplicity g k) 0)) x y) :
      (r.lo < leftCut g k → ∃ p ∈ outerRails t x y, r.port=p.port.comp (label g k 0 (-10))) ∧
      (rightCut g k < r.hi → ∃ p ∈ outerRails t x y, r.port=p.port.comp (label g k (2*multiplicity g k) 10)) := by
    induction t generalizing x y with
    | one l =>
      obtain ⟨hl,hr⟩ := snake_extreme g k _ 0 l ht x y x y hm
      exact ⟨fun he ↦ (hl he).2,fun he ↦ by simpa [outerRails,lastIndex_eq] using (hr he).2⟩
    | three a R m L b ha hm' hb =>
      obtain ⟨ha',_,hm'',_,hb'⟩ := ht
      simp only [Sweep.subst,outerRails,List.mem_append,List.mem_reverse] at hm
      simp only [outerRails,List.mem_append,List.mem_reverse]
      rcases hm with (h|h)|h
      · obtain ⟨lo,hi⟩ := ha ha' _ _ h
        constructor <;> intro ht <;> first
          | obtain ⟨p,hp,e⟩ := lo ht; exact ⟨p,Or.inl (Or.inl hp),e⟩
          | obtain ⟨p,hp,e⟩ := hi ht; exact ⟨p,Or.inl (Or.inl hp),e⟩
      · obtain ⟨lo,hi⟩ := hm' hm'' _ _ h
        constructor <;> intro ht <;> first
          | obtain ⟨p,hp,e⟩ := lo ht; exact ⟨p,Or.inl (Or.inr hp),e⟩
          | obtain ⟨p,hp,e⟩ := hi ht; exact ⟨p,Or.inl (Or.inr hp),e⟩
      · obtain ⟨lo,hi⟩ := hb hb' _ _ h
        constructor <;> intro ht <;> first
          | obtain ⟨p,hp,e⟩ := lo ht; exact ⟨p,Or.inr hp,e⟩
          | obtain ⟨p,hp,e⟩ := hi ht; exact ⟨p,Or.inr hp,e⟩
  exact aux _ (stage_central g k) 0 1 hr


private theorem paired_index_eq (g : Regime) (k : ℕ) (p q : Rail)
    (hp : p ∈ outerRails (stages g k).itinerary 0 1) (hq : q ∈ outerRails (stages g k).itinerary 0 1)
    (high : Bool) (i j : ℕ) (hi : i ≤ 2*multiplicity g k) (hj : j ≤ 2*multiplicity g k)
    (he : p.port.comp (label g k i (if high then 10 else -10)) =
      q.port.comp (label g k j (if high then 10 else -10))) : i=j := by
  obtain ⟨a,ha⟩ := rail_has_address g k p hp
  obtain ⟨b,hb⟩ := rail_has_address g k q hq
  let l : Lane := if high then .right else .left
  let ci : StageCell g k := ⟨i,by omega⟩
  let cj : StageCell g k := ⟨j,by omega⟩
  have h : addressPort g (k+1) (a,ci,l) = addressPort g (k+1) (b,cj,l) := by
    rw [ha,hb] at he
    cases high <;> exact he
  exact congrArg (fun a : Address g (k+1) ↦ a.2.1.val) (addressPort_injective g (k+1) h)

/-- A collision with a fresh paired outer turn occurs only at its incident
endpoint disk. This holds for every *actual* child rail and for transverse
offsets throughout the enlarged radius used by the short-chord proof. -/
theorem outer_turn_actual_contact (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k)
    (p : Rail) (hp : p ∈ outerRails (stages g k).itinerary 0 1) (high : Bool)
    (parity : j%2 = if high then 0 else 1) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) (x : ℝ) (hx : x ∈ Icc r.lo r.hi)
    (v w : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1)) (t : I) :
    let off : ℝ := if high then 10 else -10
    let plane := if high then b (k+1) else a (k+1)
    let side : ℝ := if high then 1 else -1
    let e := outerBend g k j p.port plane side off
    e.run v t = (x,r.port w) → x=e.station ∧ v=w ∧
      ((t=0 ∧ r.port=p.port.comp (label g k j off)) ∨
       (t=1 ∧ r.port=p.port.comp (label g k (j+1) off))) := by
  intro off plane side e hit
  let s := radius g (k+1)
  let f := trackSigns (width g k)
  have hsp : 0 < s := radius_pos ..
  have hs : side^2=1 := by cases high <;> norm_num [side]
  obtain ⟨addr,ha⟩ := rail_has_address g k p hp
  have his : Isometry p.port := ha ▸ addressPort_isometry g k addr
  have hc : dist (xyz (e.run v t)) (xyz (x,r.port w)) < 5*s := by rw [hit,dist_self]; positivity
  have hor := short_outer_to_actual_rail g k j hj p hp high r hr x hx v w hv hw t hc
  have hd : dist (point g k j off) (point g k (j+1) off) = 40*s :=
    gridPoint_edge (snake_next (width_pos g k) j) _ hsp.le _
  have huv : ‖v‖ + ‖w‖ < dist (point g k j off) (point g k (j+1) off) := by
    change ‖v‖ ≤ 7/2*s at hv; change ‖w‖ ≤ 7/2*s at hw; rw [hd]; linarith
  have hv' : ‖v‖ < 4*s := by change ‖v‖ ≤ 7/2*s at hv; linarith
  obtain ⟨uL,uR⟩ := stage_unpaired_rail g k hr
  have hcut (m : ℕ) (hm : m=j ∨ m=j+1) (hl : r.port=p.port.comp (label g k m off)) :
      side*(x-(plane-side*(4*s))) ≤ 0 := by
    have hm' : m ≤ 2*multiplicity g k := by omega
    cases high
    · have hL : leftCut g k ≤ r.lo := by
        by_contra! he
        obtain ⟨q,hq,eq⟩ := uL he
        have hidx := paired_index_eq g k p q hp hq false m 0 hm' (by omega) (hl.symm.trans eq)
        simp at parity; omega
      change -1*(x-(a (k+1)-(-1)*(4*s))) ≤ 0
      change a (k+1)+4*s ≤ r.lo at hL
      linarith [hx.1]
    · have hR : r.hi ≤ rightCut g k := by
        by_contra! he
        obtain ⟨q,hq,eq⟩ := uR he
        have hidx := paired_index_eq g k p q hp hq true m _ hm' le_rfl (hl.symm.trans eq)
        simp at parity; omega
      change 1*(x-(b (k+1)-1*(4*s))) ≤ 0
      change r.hi ≤ b (k+1)-4*s at hR
      linarith [hx.2]
  rcases hor with hl|hl
  · have h := (roundBend_incident_contact p.port his.injective plane side (4*s) _ _ (f j) (f (j+1)) hs false
      hv' huv x (hcut j (Or.inl rfl) hl) t).mp
      (show xyz (e.run v t) = xyz (x,p.port (label g k j off w)) by rw [hit,hl]; rfl)
    exact ⟨h.2.1,h.2.2,Or.inl ⟨h.1,hl⟩⟩
  · have h := (roundBend_incident_contact p.port his.injective plane side (4*s) _ _ (f j) (f (j+1)) hs true
      hv' huv x (hcut (j+1) (Or.inr rfl) hl) t).mp
      (show xyz (e.run v t) = xyz (x,p.port (label g k (j+1) off w)) by rw [hit,hl]; rfl)
    exact ⟨h.2.1,h.2.2,Or.inr ⟨h.1,hl⟩⟩

end Shortcut.Tube
