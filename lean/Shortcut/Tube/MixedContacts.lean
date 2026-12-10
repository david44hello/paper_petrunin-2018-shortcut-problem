/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedVisits
import all Shortcut.Tube.MixedVisits
import all Shortcut.Tube.Construction

/-! # Parent localization and endpoint contact for actual child visits -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set

/-- The plateau of a parallel track can move off the old turnaround plane.
The shared join is at the old parameter and label. -/
theorem offset_plateau_height (P : Port) (plane side rad : ℝ) (p q : Space 2)
    (f g : Signs) (v : Space 2) :
    (((roundBend P plane side rad p q f g).run v) ⟨1/2, by constructor <;> norm_num⟩).1 =
      plane-side*inner ℝ (signedVec f v) (‖q-p‖⁻¹ • (q-p)) := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let r := rad-inner ℝ (signedVec f v) e
  let z := slot p f v
  let w := slot q g v
  let enter := quarter x side r z e
  let leave := quarter x side r w (-e)
  let mid := Path.segment (x+side*r,z+r • e) (x+side*r,w+r • (-e))
  let h : Set.Icc (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  change (((enter.trans mid).trans leave.symm) h).1 = _
  rw [Path.trans_apply,dite_eq_left (show (h : ℝ) ≤ 1/2 from le_rfl)]
  have ht (hh : (2*(h:ℝ)) ∈ Set.Icc (0:ℝ) 1) : (⟨2*(h:ℝ),hh⟩ : Set.Icc (0:ℝ) 1) = 1 :=
    Subtype.ext (by dsimp [h]; norm_num)
  rw [ht,Path.target]
  dsimp [x,r,e]; ring

/-- The unpaired strand is forced by the actual rail occurrence even when
the compared points have different longitudinal coordinates by a short chord. -/
theorem close_outer_forces_slot (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc r.lo r.hi) (P : Port) (j : ℕ) (hj : j < 2*multiplicity g k)
    (high : Bool) (v w : Space 2) (hv : ‖v‖ ≤ radius g (k+1)) (t : Set.Icc (0:ℝ) 1) :
    let off : ℝ := if high then 10 else -10
    let y := if high then b (k+1) else a (k+1)
    let side : ℝ := if high then 1 else -1
    let F := trackSigns (width g k)
    let turn := roundBend P y side (4*radius g (k+1)) (point g k j off)
      (point g k (j+1) off) (F j) (F (j+1))
    dist (xyz (turn.run v t)) (xyz (x,r.port w)) < 5*radius g (k+1) →
    ∃ i, i ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails (stages g k).itinerary 0 1,
      r.port = p.port.comp (label g k i off) := by
  intro off y side F turn h
  have ho : |off| ≤ 10 := by cases high <;> norm_num [off]
  have hside : |side| ≤ 1 := by cases high <;> norm_num [side]
  obtain ⟨_,_,_,hZ⟩ := roundBend_region P y side _ _ (point g k j off) (point g k (j+1) off)
    (F j) (F (j+1)) (radius_pos ..) (radius_contract ..) hside
    (gridPoint_inside g k j (by omega) ho).le (gridPoint_inside g k (j+1) (by omega) ho).le hv
    (Set.mem_range_self t)
  change |(turn.run v t).1-y| ≤ 9*radius g (k+1) at hZ
  have hc : |(turn.run v t).1-x| < 5*radius g (k+1) :=
    (show dist (xyz (turn.run v t) 0) (xyz (x,r.port w) 0) ≤ _ from PiLp.dist_apply_le _ _ 0).trans_lt h
  obtain ⟨i,hi,p,hp,hr',hl'⟩ := outer_active_slots g k r hr
  refine ⟨i,hi,p,hp,?_⟩
  obtain ⟨_,hac,_,hdb,_⟩ := layout g k
  have hs := radius_pos g (k+1)
  cases high
  · apply hl'
    dsimp [y] at hZ
    linarith [hx.1,(abs_le.mp hZ).2,(abs_lt.mp hc).1]
  · apply hr'
    dsimp [y] at hZ
    linarith [hx.2,(abs_le.mp hZ).1,(abs_lt.mp hc).2]


open scoped unitInterval RealInnerProductSpace

/-- Except for the two endpoint disks, the entire open rounded turn lies
strictly beyond its tangent station. This excludes collisions with either
attached longitudinal rod even when the two time parameters differ. -/
theorem roundBend_interior_side (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs)
    (hs : side^2 = 1) (v : Space 2) (hv : ‖v‖ < rad) (t : I)
    (ht₀ : (0:ℝ) < t) (ht₁ : (t:ℝ) < 1) :
    0 < side * (((roundBend P plane side rad p q f g).run v t).1 - (plane-side*rad)) := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let r := rad-inner ℝ (signedVec f v) e
  let U := slot p f v
  let V := slot q g v
  let enter := quarter x side r U e
  let leave := quarter x side r V (-e)
  let mid := Path.segment (x+side*r,U+r • e) (x+side*r,V+r • (-e))
  have he : ‖e‖ ≤ 1 := by
    by_cases h : q-p = 0 <;> simp [e,h,norm_smul]
  have hr : 0 < r := by
    have hi := (real_inner_le_norm (signedVec f v) e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
    rw [norm_signedVec] at hi
    dsimp [r]; linarith
  have hq (z d : Space 2) (u : I) (hu : (0:ℝ)<u) :
      0 < side*((quarter x side r z d u).1-x) := by
    change 0 < side*(x+side*r*Real.sin (u.val*(Real.pi/2))-x)
    have hsn : 0 < Real.sin (u.val*(Real.pi/2)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hu (by linarith [Real.pi_pos]))
      (by nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) Real.pi_pos.le,Real.pi_pos])
    nlinarith [mul_pos hr hsn,congrArg (· * (r*Real.sin (u.val*(Real.pi/2)))) hs]
  change 0 < side*((((enter.trans mid).trans leave.symm) t).1-x)
  simp only [Path.trans_apply,Path.symm_apply]
  split
  · split
    · apply hq; change 0 < 2*(2*(t:ℝ)); linarith
    · rw [show ∀ u : I, (mid u).1 = x+side*r by
        intro u; simp [mid,Path.segment_apply,AffineMap.lineMap_apply_module]; ring]
      nlinarith [congrArg (· * r) hs]
  · apply hq
    change 0 < 1-(2*(t:ℝ)-1); linarith

/-- A point of a straight incident rail on the inward side of the tangent
station cannot meet a disk in the open arc/plateau portion of the turn. -/
theorem roundBend_touch_station (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs)
    (hs : side^2=1) {v : Space 2} (hv : ‖v‖ < rad) (t : I) {z : Cylinder}
    (hz : side*(z.1-(plane-side*rad)) ≤ 0)
    (heq : xyz ((roundBend P plane side rad p q f g).run v t) = xyz z) :
    t = 0 ∨ t = 1 := by
  by_contra! h
  have he : ((roundBend P plane side rad p q f g).run v t).1 = z.1 :=
    congrArg (fun u : Space 3 ↦ u 0) heq
  have h0 : (t:ℝ) ≠ 0 := fun ht ↦ h.1 (Subtype.ext ht)
  have h1 : (t:ℝ) ≠ 1 := fun ht ↦ h.2 (Subtype.ext ht)
  have hi := roundBend_interior_side P plane side rad p q f g hs v hv t
    (lt_of_le_of_ne t.2.1 h0.symm) (lt_of_le_of_ne t.2.2 h1)
  rw [he] at hi
  exact hi.not_ge hz


/-- Position of an outer turn from one matched pair. The two pairings use
different starting parity and different normal translations. -/
def outerBend (g : Regime) (k j : ℕ) (P : Port) (plane side off : ℝ) :=
  roundBend P plane side (4*radius g (k+1)) (point g k j off) (point g k (j+1) off)
    (trackSigns (width g k) j) (trackSigns (width g k) (j+1))

private theorem edge_iso_data (g : Regime) (k j : ℕ) (P : Port) (hP : Isometry P) (plane side off : ℝ)
    (hs : side^2=1) : FiberIso (outerBend g k j P plane side off).run := by
  let W := width g k
  let a := snake W j
  let b := snake W (j+1)
  let p := point g k j off
  let q := point g k (j+1) off
  let e := ‖q-p‖⁻¹ • (q-p)
  have h := snake_next (width_pos g k) j
  have hn : ‖q-p‖ = 40*radius g (k+1) := by
    rw [← dist_eq_norm,dist_comm]; exact gridPoint_edge h _ (radius_pos ..).le _
  have hpq : q ≠ p := by intro he; rw [he,sub_self,norm_zero] at hn; linarith [radius_pos g (k+1)]
  have he : ‖e‖ = 1 := by simp [e,norm_smul,sub_ne_zero.mpr hpq]
  apply roundBend_iso P hP _ _ _ _ _ _ _ hs he
  apply reflect_axis _ (axis a b) _ he
  intro i hi
  suffices q i = p i by simp [e,PiLp.sub_apply,this]
  unfold axis at hi
  split at hi
  · fin_cases i <;> simp_all [point,gridPoint,p,q,a,b,W]
  · have hy : a.2 = b.2 := by rcases h with h|h|h|h <;> dsimp [a,b,W] at * <;> omega
    fin_cases i <;> simp_all [point,gridPoint,p,q,a,b,W]

/-- All disks of distinct nonincident rounded outer turns in the same pairing
are separated even when the two arc parameters are unrelated. -/
theorem outer_turn_pair_gap (g : Regime) (k start i j : ℕ) (hne : i ≠ j)
    (P : Port) (hP : Isometry P) (plane side off : ℝ) (hs : side^2=1)
    (v w : Space 2) (t u : I) :
    40*radius g (k+1)-‖v‖-‖w‖ ≤ dist
      (xyz ((outerBend g k (start+2*i) P plane side off).run v t))
      (xyz ((outerBend g k (start+2*j) P plane side off).run w u)) := by
  let E (a : ℕ) := outerBend g k a P plane side off
  let W := width g k
  let s := radius g (k+1)
  have hpos : 0 < s := radius_pos .. 
  have center (a : ℕ) (v : I) : ∃ t ∈ Icc (0:ℝ) 1, ((E a).run 0 v).2 =
      P (transverse (point g k a off) (point g k (a+1) off) t) := by
    have hn : ‖point g k (a+1) off-point g k a off‖ = 40*s := by
      rw [← dist_eq_norm,dist_comm]; exact gridPoint_edge (snake_next (width_pos ..) _) _ hpos.le _
    have hp : point g k a off ≠ point g k (a+1) off := by
      intro he; rw [he,sub_self,norm_zero] at hn; linarith
    exact roundBend_shadow _ _ _ _ _ _ _ _ (by positivity) hp (by change 2*(4*s) ≤ _; linarith) v
  obtain ⟨a,ha,he⟩ := center (start+2*i) t
  obtain ⟨b,hb,hf⟩ := center (start+2*j) u
  have h0 := projection_le ((E (start+2*i)).run 0 t) ((E (start+2*j)).run 0 u)
  rw [he,hf,hP.dist_eq] at h0
  have hD : 40*s ≤ dist (xyz ((E (start+2*i)).run 0 t)) (xyz ((E (start+2*j)).run 0 u)) :=
    (paired_steps_separated W (width_pos ..) hpos.le off start i j hne ha hb).trans h0
  have htri := dist_triangle4 (xyz ((E (start+2*i)).run 0 t)) (xyz ((E (start+2*i)).run v t))
    (xyz ((E (start+2*j)).run w u)) (xyz ((E (start+2*j)).run 0 u))
  have huv := (edge_iso_data g k (start+2*i) P hP plane side off hs t).dist_eq (0:Space 2) v
  have hvw := (edge_iso_data g k (start+2*j) P hP plane side off hs u).dist_eq w (0:Space 2)
  change dist (xyz ((E _).run 0 t)) (xyz ((E _).run v t)) = _ at huv
  change dist (xyz ((E _).run w u)) (xyz ((E _).run 0 u)) = _ at hvw
  rw [huv,hvw,dist_zero_left,dist_zero_right] at htri
  change 40*s-‖v‖-‖w‖ ≤ _
  linarith


theorem xyz_injective : Function.Injective xyz := by
  intro p q h
  apply Prod.ext (congrArg (fun z : Space 3 ↦ z 0) h)
  ext i
  fin_cases i
  · exact congrArg (fun z : Space 3 ↦ z 1) h
  · exact congrArg (fun z : Space 3 ↦ z 2) h

/-- The only possible contact between a rounded turn and either attached
straight track is its common endpoint disk, with the *same* transverse
parameter. The claim concerns independent times and offsets. -/
theorem roundBend_incident_contact (P : Port) (hP : Function.Injective P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (outgoing : Bool)
    {v w : Space 2} (hv : ‖v‖ < rad) (hvw : ‖v‖ + ‖w‖ < dist p q)
    (x : ℝ) (hx : side*(x-(plane-side*rad)) ≤ 0) (t : I) :
    let Z := if outgoing then slot q g else slot p f
    xyz ((roundBend P plane side rad p q f g).run v t) = xyz (x,P (Z w)) ↔
      t = (if outgoing then 1 else 0) ∧ x = plane-side*rad ∧ v=w := by
  intro Z
  have mismatch (a b : Space 2) (F G : Signs) (h : ‖v‖+‖w‖ < dist a b) :
      P (slot a F v) ≠ P (slot b G w) := by
    intro he
    have htri := dist_triangle a (slot a F v) b
    conv at htri => rhs; arg 2; rw [hP he]
    have h₁ : dist a (slot a F v) = ‖v‖ := by simp [slot,dist_eq_norm,norm_signedVec]
    have h₂ : dist (slot b G w) b = ‖w‖ := by simp [slot,dist_eq_norm,norm_signedVec]
    linarith
  constructor
  · intro he
    have hz := xyz_injective he
    obtain ht|ht := roundBend_touch_station P plane side rad p q f g hs hv t hx he
    · subst t
      rw [Path.source] at hz
      have hh := congrArg Prod.fst hz
      have hp := congrArg Prod.snd hz
      change plane-side*rad=x at hh
      change P (slot p f v) = P (Z w) at hp
      cases outgoing
      · exact ⟨rfl,hh.symm,(slot_isometry p f).injective (hP hp)⟩
      · exact False.elim (mismatch p q f g hvw hp)
    · subst t
      rw [Path.target] at hz
      have hh := congrArg Prod.fst hz
      have hp := congrArg Prod.snd hz
      change plane-side*rad=x at hh
      change P (slot q g v) = P (Z w) at hp
      cases outgoing
      · exact False.elim (mismatch q p g f (by simpa [dist_comm] using hvw) hp)
      · exact ⟨rfl,hh.symm,(slot_isometry q g).injective (hP hp)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    cases outgoing <;> simp [Z] <;> rfl

private theorem rail_port_isometry (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g k).itinerary 0 1) : Isometry r.port := by
  induction k generalizing r with
  | zero =>
    have he : r = ⟨basePort,0,1⟩ := by simpa [stages,innerRails,outerRails] using hr
    subst r
    apply Isometry.of_dist_eq; simp [basePort]
  | succ k ih =>
    obtain ⟨j,_,p,hp,hl⟩ := advance_rail g k _ 0 1 r hr
    rcases hl with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩ <;> rw [he] <;> exact (ih p hp).comp (slot_isometry _ _)

/-- A short chord from a fresh bend to any actual child rod locates its
parent transverse port to less than one parent radius, even for enlarged
child disks. This is strictly inside the ten-radius parent rod separation. -/
theorem fresh_turn_close_parent (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) (P : Port) (hP : Isometry P)
    (plane side : ℝ) (p q : Space 2) (f h : Signs) (hs : |side| ≤ 1)
    (hp : ‖p‖ ≤ 36/100*radius g k) (hq : ‖q‖ ≤ 36/100*radius g k)
    (x : ℝ) (v w : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    (t : I) (hc : dist (xyz ((roundBend P plane side (4*radius g (k+1)) p q f h).run v t))
      (xyz (x,r.port w)) < 5*radius g (k+1)) :
    ∃ j, j ≤ 2*multiplicity g k ∧ ∃ Q ∈ outerRails (stages g k).itinerary 0 1,
      ChildRail g k j Q.port r ∧ dist (P 0) (Q.port 0) < radius g k := by
  obtain ⟨j,hj,Q,hQ,hrQ⟩ := advance_rail g k _ 0 1 r hr
  refine ⟨j,hj,Q,hQ,hrQ,?_⟩
  let e := roundBend P plane side (4*radius g (k+1)) p q f h
  obtain ⟨u,hu,hub,_⟩ := roundBend_region_wide P plane side _ _ p q f h (radius_pos ..)
    (radius_contract ..) hs hp hq hv (Set.mem_range_self t)
  change (e.run v t).2 = P u at hu
  have hrb : dist (r.port w) (Q.port 0) ≤ thin g k := by
    rcases hrQ with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩ <;> rw [he] <;>
      simp only [ContinuousMap.comp_apply,(rail_port_isometry g k Q hQ).dist_eq,dist_zero_right] <;>
      exact small_slot g k j (by omega) (by norm_num) _ w hw
  have htri := dist_triangle4 (P 0) (P u) (r.port w) (Q.port 0)
  rw [hP.dist_eq,dist_zero_left] at htri
  have hh := (projection_le (e.run v t) (x,r.port w)).trans_lt hc
  rw [hu] at hh
  dsimp only [thin] at hrb
  linarith [radius_contract g k,radius_pos g k]


/-- A short chord between an outer turn and a longitudinal visit locates an
actual previous-stage rod to within one parent radius. If it is the turn's
own parent rod, the only possibilities are its two incident cell labels.
The two evaluated disks may have radius `7 s / 2`. -/
theorem outer_mixed_localization (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k)
    (P : Port) (hP : Isometry P) (high : Bool) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) (x : ℝ) (hx : x ∈ Icc r.lo r.hi)
    (v w : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1)) (t : I) :
    let off : ℝ := if high then 10 else -10
    let plane := if high then b (k+1) else a (k+1)
    let side : ℝ := if high then 1 else -1
    let e := outerBend g k j P plane side off
    dist (xyz (e.run v t)) (xyz (x,r.port w)) < 5*radius g (k+1) →
    ∃ m, m ≤ 2*multiplicity g k ∧ ∃ Q ∈ outerRails (stages g k).itinerary 0 1,
      dist (P 0) (Q.port 0) < radius g k ∧ r.port = Q.port.comp (label g k m off) ∧
        (Q.port = P → m=j ∨ m=j+1) := by
  intro off plane side e hc
  have ho : |off| ≤ 10 := by cases high <;> norm_num [off]
  have hside : |side| ≤ 1 := by cases high <;> norm_num [side]
  have hs : side^2=1 := by cases high <;> norm_num [side]
  have h1 := (gridPoint_inside g k j (by omega) ho).le
  have h2 := (gridPoint_inside g k (j+1) (by omega) ho).le
  obtain ⟨m,hm,Q,hQ,hclass,hnear⟩ := fresh_turn_close_parent g k r hr P hP plane side
    (point g k j off) (point g k (j+1) off) _ _ hside h1 h2 x v w hv hw t hc
  obtain ⟨_,_,_,hz⟩ := roundBend_region_wide P plane side _ _ (point g k j off) (point g k (j+1) off)
    (trackSigns (width g k) j) (trackSigns (width g k) (j+1)) (radius_pos ..) (radius_contract ..)
    hside h1 h2 hv (Set.mem_range_self t)
  change |(e.run v t).1-plane| ≤ 9*radius g (k+1) at hz
  have hdist : |(e.run v t).1-x| < 5*radius g (k+1) :=
    (PiLp.dist_apply_le (xyz (e.run v t)) (xyz (x,r.port w)) 0).trans_lt hc
  have hlabel : r.port = Q.port.comp (label g k m off) := by
    obtain ⟨_,hac,_,hdb,_⟩ := layout g k
    have := radius_pos g (k+1)
    cases high
    · dsimp [plane] at hz
      have hl : r.lo < c (k+1)+4*radius g (k+1) := by linarith [hx.1,(abs_lt.mp hdist).1,(abs_le.mp hz).2]
      rcases hclass with ⟨he,_⟩|⟨_,he,_⟩|⟨_,he⟩
      · exact he
      · exact (hl.ne he).elim
      · exact (hl.ne he).elim
    · dsimp [plane] at hz
      have hh : d (k+1)-4*radius g (k+1) < r.hi := by linarith [hx.2,(abs_lt.mp hdist).2,(abs_le.mp hz).1]
      rcases hclass with ⟨_,he⟩|⟨_,_,he⟩|⟨he,_⟩
      · exact (hh.ne he.symm).elim
      · exact (hh.ne he.symm).elim
      · exact he
  refine ⟨m,hm,Q,hQ,hnear,hlabel,?_⟩
  intro he
  by_contra! hn
  have hgap := outer_turn_rail_gap g k j m hn.1 hn.2 P hP plane side off hs x v w t
  rw [hlabel,he] at hc
  change dist (xyz (e.run v t)) (xyz (x,P (label g k m off w))) < _ at hc
  change 40*radius g (k+1)-‖v‖-‖w‖ ≤ dist (xyz (e.run v t)) (xyz (x,P (label g k m off w))) at hgap
  linarith [radius_pos g (k+1)]

private theorem inner_rail_extents (g : Regime) (k : ℕ) {A B : Port} (l : Inner A B)
    (hs : innerSafe g k l) (x y : ℝ) (hx : x ≤ c k+4*radius g k) (hy : d k-4*radius g k ≤ y)
    (r : Rail) (hr : r ∈ innerRails l x y) :
    r.lo ≤ c k+4*radius g k ∧ d k-4*radius g k ≤ r.hi := by
  induction l generalizing x y with
  | one rod =>
    cases rod
    simp only [innerRails,List.mem_singleton] at hr
    subst r; exact ⟨hx,hy⟩
  | three a R m L b ha hm hb =>
    obtain ⟨h₁,hR,h₂,hL,h₃⟩ := hs
    simp only [innerRails,List.mem_append,List.mem_reverse] at hr
    rcases hr with (h|h)|h
    · exact ha h₁ _ _ hx hR h
    · exact hm h₂ _ _ hL hR h
    · exact hb h₃ _ _ hL hy h

/-- Every actual horizontal visit crosses the common central slab. Thus no
two successive primitive turns are separated by a zero-length longitudinal
piece, even when one of them is inherited. -/
theorem stage_rail_extents (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g k).itinerary 0 1) :
    r.lo ≤ 36/100 ∧ 64/100 ≤ r.hi := by
  have hR (n : ℕ) : radius g n ≤ 1/10000 := by
    induction n with
    | zero => rfl
    | succ n ih => linarith [radius_contract g n,radius_pos g (n+1)]
  obtain ⟨ha,ha',ha'',hc,hc',hc'',hd,hd',hd'',hb,hb',hb''⟩ := planes_order k
  have h (t : Stage) (hs : t.Safe g k) (hr : r ∈ outerRails t.itinerary 0 1) :
      r.lo ≤ c k+4*radius g k ∧ d k-4*radius g k ≤ r.hi := by
    suffices ∀ {A B} (l : Outer A B) (x y : ℝ),
        l.Check (innerSafe g k) (· ≤ a k+4*radius g k) (b k-4*radius g k ≤ ·) →
        x ≤ a k+4*radius g k → b k-4*radius g k ≤ y → r ∈ outerRails l x y →
        r.lo ≤ c k+4*radius g k ∧ d k-4*radius g k ≤ r.hi from
      this t.itinerary 0 1 hs (by linarith [radius_pos g k]) (by linarith [radius_pos g k]) hr
    intro A B l
    induction l with
    | one l =>
      intro x y hl hx hy hr
      exact inner_rail_extents g k l hl _ _ (by linarith) (by linarith) _ hr
    | three f R m L b h₁ h₂ h₃ =>
      intro x y hs hx hy hr
      obtain ⟨hf,hR,hm,hL,hb⟩ := hs
      simp only [outerRails,List.mem_append,List.mem_reverse] at hr
      rcases hr with (h|h)|h
      · exact h₁ _ _ hf hx hR h
      · exact h₂ _ _ hm hL hR h
      · exact h₃ _ _ hb hL hy h
  obtain ⟨h₁,h₂⟩ := h _ (stages_safe g k) hr
  constructor <;> linarith [hR k]

end Shortcut.Tube
