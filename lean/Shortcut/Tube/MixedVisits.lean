/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction

/-! # Localization and separation of mixed visits to the constructed tubes -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

open Set

/-- Each concrete visit to a longitudinal rod, with its two exact cuts.
The middle subword appears in the traversal in the reverse order. -/
structure Rail where
  port : Port
  lo : ℝ
  hi : ℝ

def innerRails {A B} : Inner A B → ℝ → ℝ → List Rail
  | .one (.line P), x, y => [⟨P,x,y⟩]
  | .three a r b l c, x, y =>
    innerRails a x r.station ++ (innerRails b l.station r.station).reverse ++ innerRails c l.station y

def outerRails {A B} : Outer A B → ℝ → ℝ → List Rail
  | .one l, x, y => innerRails l x y
  | .three a r b l c, x, y =>
    outerRails a x r.station ++ (outerRails b l.station r.station).reverse ++ outerRails c l.station y

/-- The actual rod and its two cuts after a triple crossing. Only the right
subcenter can pass above the right inner station, and only the left subcenter
can pass below the left one. This applies to forward and reverse traversals. -/
theorem innerRails_pass (g : Regime) (k j : ℕ) {A B} (l : Inner A B) (x y : ℝ)
    (r : Rail) (hr : r ∈ innerRails (innerPass g k j l) x y) :
    ∃ p ∈ innerRails l x y,
      (r.port = p.port.comp (label g k j (-10)) ∧ r.lo = p.lo ∧ r.hi = d (k+1)-4*radius g (k+1)) ∨
      (r.port = p.port.comp (slot (point g k j 0) (flip (trackSigns (width g k) j) 0)) ∧
        r.lo = c (k+1)+4*radius g (k+1) ∧ r.hi = d (k+1)-4*radius g (k+1)) ∨
      (r.port = p.port.comp (label g k j 10) ∧ r.lo = c (k+1)+4*radius g (k+1) ∧ r.hi = p.hi) := by
  induction l generalizing x y with
  | one t =>
    cases t
    simp only [innerPass,Sweep.subst,tripling,innerRails,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false,roundBend,
      neg_mul,one_mul,sub_neg_eq_add] at hr ⊢
    rcases hr with rfl|rfl|rfl <;> simp [label]
  | three u R m L v hu hm hv =>
    simp only [innerPass,Sweep.subst,innerRails,List.mem_append,List.mem_reverse] at hr
    simp only [innerRails,List.mem_append,List.mem_reverse]
    rcases hr with (h|h)|h
    · obtain ⟨p,hp,hp'⟩ := hu _ _ h; exact ⟨p,Or.inl (Or.inl hp),hp'⟩
    · obtain ⟨p,hp,hp'⟩ := hm _ _ h; exact ⟨p,Or.inl (Or.inr hp),hp'⟩
    · obtain ⟨p,hp,hp'⟩ := hv _ _ h; exact ⟨p,Or.inr hp,hp'⟩

private theorem along_axis_mem {p q : Space 2} (hne : p ≠ q) {u : ℝ}
    (hu : 0 ≤ u) (hle : u ≤ ‖q-p‖) :
    p+u • (‖q-p‖⁻¹ • (q-p)) ∈ segment ℝ p q := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [segment_eq_image_lineMap]
  refine ⟨u/‖q-p‖,⟨div_nonneg hu hd.le,(div_le_one hd).mpr hle⟩,?_⟩
  rw [AffineMap.lineMap_apply_module',div_eq_mul_inv,smul_smul,add_comm]

/-- At every parameter the projection of the center of the *rounded* connector
is on the original transverse step. -/
theorem roundBend_shadow (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs)
    (hr : 0 ≤ rad) (hpq : p ≠ q) (hL : 2*rad ≤ ‖q-p‖) (t : Set.Icc (0:ℝ) 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ((roundBend P plane side rad p q f g).run 0 t).2 =
      P (transverse p q u) := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let r := rad-inner ℝ (signedVec f 0) e
  let z := slot p f 0
  let w := slot q g 0
  let enter := quarter x side r z e
  let leave := quarter x side r w (-e)
  let mid := Path.segment (x+side*r,z+r • e) (x+side*r,w+r • (-e))
  let S := (Set.univ : Set ℝ) ×ˢ segment ℝ p q
  have hzero : signedVec f 0 = 0 := by ext i; fin_cases i <;> simp [signedVec]
  have hr' : r = rad := by simp [r,hzero]
  have bounds (t : Set.Icc (0:ℝ) 1) :
      0 ≤ r*(1-Real.cos (t.val*(Real.pi/2))) ∧ r*(1-Real.cos (t.val*(Real.pi/2))) ≤ ‖q-p‖ := by
    rw [hr']
    exact ⟨mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one _)), (show rad*(1-_) ≤ 2*rad by
      nlinarith [mul_nonneg hr (show 0 ≤ 1+Real.cos (t.val*(Real.pi/2)) by linarith [Real.neg_one_le_cos (t.val*(Real.pi/2))])]).trans hL⟩
  have he : Set.range enter ⊆ S := by
    rintro _ ⟨t,rfl⟩
    refine ⟨trivial,?_⟩
    change z+_ • e ∈ _
    rw [show z=p from slot_zero ..]
    exact along_axis_mem hpq (bounds t).1 (bounds t).2
  have hq : Set.range leave ⊆ S := by
    rintro _ ⟨t,rfl⟩
    refine ⟨trivial,?_⟩
    change w+_ • (-e) ∈ _
    rw [show w=q from slot_zero ..,segment_symm]
    have hh : -e = ‖p-q‖⁻¹ • (p-q) := by simp [e,norm_sub_rev p q,← smul_neg]
    rw [hh]
    exact along_axis_mem hpq.symm (bounds t).1 (by simpa [norm_sub_rev p q] using (bounds t).2)
  have hm : Set.range mid ⊆ S := by
    rw [Path.range_segment]
    exact ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).prod (convex_segment p q)).segment_subset
      (he enter.target_mem_range) (hq leave.target_mem_range)
  have hall : Set.range ((enter.trans mid).trans leave.symm) ⊆ S := by
    simpa only [Path.trans_range,Path.symm_range,Set.union_subset_iff] using And.intro ⟨he,hm⟩ hq
  obtain ⟨_,h⟩ := hall (Set.mem_range_self t)
  rw [segment_eq_image_lineMap] at h
  obtain ⟨u,hu,heq⟩ := h
  refine ⟨u,hu,?_⟩
  exact congrArg P ((heq.symm).trans (AffineMap.lineMap_apply_module p q u))


theorem reflect_axis (f : Signs) (i : Fin 2) (e : Space 2) (he : ‖e‖ = 1)
    (hz : ∀ j, j ≠ i → e j = 0) : Reflects f (flip f i) e := by
  have h2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [← Fin.sum_univ_two (fun j ↦ (e j)^2),← EuclideanSpace.real_norm_sq_eq,he,one_pow]
  fin_cases i
  · have h1 := hz 1 (by decide)
    have h0 : e 0 = 1 ∨ e 0 = -1 := sq_eq_one_iff.mp (by simpa [h1] using h2)
    intro v; ext j; fin_cases j <;> rcases h0 with h|h <;> cases hf : f 0 <;>
      simp [flip,signedVec,PiLp.inner_apply,Fin.sum_univ_two,PiLp.sub_apply,h,h1,hf]
    all_goals ring
  · have h0 := hz 0 (by decide)
    have h1 : e 1 = 1 ∨ e 1 = -1 := sq_eq_one_iff.mp (by simpa [h0] using h2)
    intro v; ext j; fin_cases j <;> rcases h1 with h|h <;> cases hf : f 1 <;>
      simp [flip,signedVec,PiLp.inner_apply,Fin.sum_univ_two,PiLp.sub_apply,h,h0,hf]
    all_goals ring

private theorem projection_le (u v : Cylinder) : dist u.2 v.2 ≤ dist (xyz u) (xyz v) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp [xyz,EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Real.dist_eq]
  nlinarith [sq_nonneg (u.1-v.1)]

private theorem centered_turn_gap (P : Port) (hP : Isometry P) (plane side rad : ℝ) (p q : Space 2)
    (f h : Signs) (axis : Fin 2) (hr : 0 ≤ rad) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad ≤ ‖q-p‖)
    (hz : ∀ j, j ≠ axis → q j = p j) (site : Space 2) (bound : ℝ)
    (hsite : ∀ t ∈ Set.Icc (0:ℝ) 1, bound ≤ dist (transverse p q t) site)
    (x : ℝ) (v w : Space 2) (t : Set.Icc (0:ℝ) 1) :
    bound-‖v‖-‖w‖ ≤ dist (xyz ((roundBend P plane side rad p q f (flip f axis)).run v t))
      (xyz (x,P (slot site h w))) := by
  let turn := roundBend P plane side rad p q f (flip f axis)
  have hd : ‖‖q-p‖⁻¹ • (q-p)‖ = 1 := by simp [norm_smul,sub_ne_zero.mpr hpq.symm]
  have ref := reflect_axis f axis _ hd (fun j hj ↦ by simp [PiLp.sub_apply,hz j hj])
  have hv := (roundBend_iso P hP plane side rad p q f _ hs hd ref t).dist_eq (0:Space 2) v
  change dist (xyz (turn.run 0 t)) (xyz (turn.run v t)) = _ at hv
  rw [dist_zero_left] at hv
  obtain ⟨a,ha,hp⟩ := roundBend_shadow P plane side rad p q f (flip f axis) hr hpq hD t
  change (turn.run 0 t).2 = P (transverse p q a) at hp
  have hh := dist_triangle4 ((turn.run 0 t).2) ((turn.run v t).2) (P (slot site h w)) (P site)
  rw [hp,hP.dist_eq,hP.dist_eq] at hh
  have hw : dist (slot site h w) site = ‖w‖ := by simp [slot,norm_signedVec,dist_eq_norm]
  have hc := projection_le (turn.run 0 t) (turn.run v t)
  rw [hp,hv] at hc
  change _ ≤ dist (xyz (turn.run v t)) (xyz (x,P (slot site h w)))
  linarith [hsite a ha,projection_le (turn.run v t) (x,P (slot site h w))]

/-- At either outer plane, the entire rounded bend and each nonincident
passing rod of the active translated lattice remain separated, including at
different longitudinal parameters and independently chosen normal offsets. -/
theorem outer_turn_rail_gap (g : Regime) (k j m : ℕ) (hm : m ≠ j) (hm' : m ≠ j+1)
    (P : Port) (hP : Isometry P) (plane side off : ℝ) (hs : side^2=1)
    (x : ℝ) (v w : Space 2) (t : Set.Icc (0:ℝ) 1) :
    let f := trackSigns (width g k)
    40*radius g (k+1)-‖v‖-‖w‖ ≤ dist
      (xyz ((roundBend P plane side (4*radius g (k+1)) (point g k j off) (point g k (j+1) off)
        (f j) (f (j+1))).run v t)) (xyz (x,P (label g k m off w))) := by
  let W := width g k
  have h := snake_next (width_pos g k) j
  have hd : ‖point g k (j+1) off-point g k j off‖ = 40*radius g (k+1) := by
    rw [← dist_eq_norm,dist_comm]; exact gridPoint_edge h _ (radius_pos ..).le _
  have hrad := radius_pos g (k+1)
  have hn : point g k j off ≠ point g k (j+1) off := by intro e; rw [e,sub_self,norm_zero] at hd; linarith
  apply centered_turn_gap P hP _ _ _ _ _ _ _ (axis (snake W j) (snake W (j+1)))
    (by positivity) hs hn (by linarith)
  · intro i hi
    unfold axis at hi
    split at hi
    · fin_cases i <;> simp_all [point,gridPoint,W]
    · have he : (snake W j).2 = (snake W (j+1)).2 := by rcases h with h|h|h|h <;> dsimp [W] at * <;> omega
      fin_cases i <;> simp_all [point,gridPoint,W]
  · intro a ha
    have dis : ∀ z, z = snake W j ∨ z = snake W (j+1) → z ≠ snake W m ∧ z ≠ snake W m := by
      intro z hz
      rcases hz with rfl|rfl <;> constructor <;> intro he <;>
        have hh := snake_injective (width_pos g k) he <;> omega
    simpa [transverse,point,W] using domino_separation W hrad.le off (Or.inr h) (Or.inl rfl) dis ha
      (by constructor <;> norm_num : (0:ℝ) ∈ Set.Icc 0 1)


private theorem innerRails_ports {A B} (l : Inner A B) (x y x' y' : ℝ) :
    (innerRails l x y).map Rail.port = (innerRails l x' y').map Rail.port := by
  induction l generalizing x y x' y' with
  | one t => cases t; rfl
  | three a r b t c ha hb hc =>
    simp only [innerRails,List.map_append]
    rw [ha x r.station x' r.station,hc t.station y t.station y']

/-- A symbolic label together with the actual inner cut forced by that label. -/
def ChildRail (g : Regime) (k j : ℕ) (P : Port) (r : Rail) : Prop :=
  (r.port = P.comp (label g k j (-10)) ∧ r.hi = d (k+1)-4*radius g (k+1)) ∨
  (r.port = P.comp (slot (point g k j 0) (flip (trackSigns (width g k) j) 0)) ∧
      r.lo = c (k+1)+4*radius g (k+1) ∧ r.hi = d (k+1)-4*radius g (k+1)) ∨
  (r.port = P.comp (label g k j 10) ∧ r.lo = c (k+1)+4*radius g (k+1))

private theorem snakePass_rail (g : Regime) (k m j : ℕ) {A B} (l : Inner A B) (X Y x y : ℝ)
    (r : Rail) (hr : r ∈ outerRails (snakePass g k l m j) x y) :
    ∃ i, j ≤ i ∧ i ≤ j+2*m ∧ ∃ p ∈ innerRails l X Y, ChildRail g k i p.port r := by
  have core (i : ℕ) (u v : ℝ) (h : r ∈ innerRails (innerPass g k i l) u v) :
      ∃ p ∈ innerRails l X Y, ChildRail g k i p.port r := by
    obtain ⟨p,hp,hr⟩ := innerRails_pass g k i l u v r h
    have hmem := List.mem_map_of_mem (f := Rail.port) hp
    rw [innerRails_ports l u v X Y] at hmem
    obtain ⟨p',hp',eq⟩ := List.mem_map.mp hmem
    refine ⟨p',hp',?_⟩
    rw [eq]
    rcases hr with ⟨h,_,hh⟩|h|⟨h,hh,_⟩
    · exact Or.inl ⟨h,hh⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h,hh⟩)
  induction m generalizing j x y with
  | zero => exact ⟨j,le_rfl,le_rfl,core j x y hr⟩
  | succ m ih =>
    simp only [snakePass,outerRails,List.mem_append,List.mem_reverse] at hr
    rcases hr with (h|h)|h
    · exact ⟨j,le_rfl,by omega,core _ _ _ h⟩
    · exact ⟨j+1,by omega,by omega,core _ _ _ h⟩
    · obtain ⟨i,hi,he,p,hp,hp'⟩ := ih _ _ _ h
      exact ⟨i,by omega,by omega,p,hp,hp'⟩

/-- Decode every child rod occurrence into one actual parent rod occurrence
and one cell index. The statement includes arbitrary endpoint cuts. -/
theorem advance_rail (g : Regime) (k : ℕ) (S : Stage) (x y : ℝ) (r : Rail)
    (hr : r ∈ outerRails (S.advance g k).itinerary x y) :
    ∃ j, j ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails S.itinerary x y, ChildRail g k j p.port r := by
  suffices ∀ {A B} (t : Outer A B) (x y : ℝ), r ∈ outerRails
      (t.subst _ _ (fun l ↦ snakePass g k l (multiplicity g k) 0)) x y →
      ∃ j, j ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails t x y, ChildRail g k j p.port r from
    this S.itinerary x y hr
  intro A B t
  induction t with
  | one l =>
    intro X Y h
    obtain ⟨i,_,hi,p,hp,he⟩ := snakePass_rail g k _ 0 l X Y X Y r h
    exact ⟨i,by omega,p,hp,he⟩
  | three a e m b c ha hm hc =>
    intro x y h
    simp only [Sweep.subst,outerRails,List.mem_append,List.mem_reverse] at h
    simp only [outerRails,List.mem_append,List.mem_reverse]
    rcases h with (h|h)|h
    · obtain ⟨i,hi,p,hp,he⟩ := ha _ _ h; exact ⟨i,hi,p,Or.inl (Or.inl hp),he⟩
    · obtain ⟨i,hi,p,hp,he⟩ := hm _ _ h; exact ⟨i,hi,p,Or.inl (Or.inr hp),he⟩
    · obtain ⟨i,hi,p,hp,he⟩ := hc _ _ h; exact ⟨i,hi,p,Or.inr hp,he⟩

/-- Near a right (left) outer turnaround, any passing longitudinal rod of
the entire recursive child stage has the right (left) slot. -/
theorem outer_active_slots (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) :
    ∃ j, j ≤ 2*multiplicity g k ∧ ∃ p ∈ outerRails (stages g k).itinerary 0 1,
      (d (k+1)-4*radius g (k+1) < r.hi → r.port = p.port.comp (label g k j 10)) ∧
      (r.lo < c (k+1)+4*radius g (k+1) → r.port = p.port.comp (label g k j (-10))) := by
  obtain ⟨j,hj,p,hp,hc⟩ := advance_rail g k _ 0 1 r hr
  refine ⟨j,hj,p,hp,?_⟩
  rcases hc with ⟨he,hu⟩|⟨_,hl,hu⟩|⟨he,hl⟩
  · exact ⟨fun h ↦ (h.ne hu.symm).elim,fun _ ↦ he⟩
  · exact ⟨fun h ↦ (h.ne hu.symm).elim,fun h ↦ (h.ne hl).elim⟩
  · exact ⟨fun _ ↦ he,fun h ↦ (h.ne hl).elim⟩


private theorem blend_in_cell (g : Regime) (k j : ℕ) (p q a : ℝ) :
    transverse (point g k j p) (point g k j q) a = point g k j ((1-a)*p+a*q) := by
  ext i
  fin_cases i <;> simp [transverse,point,gridPoint] <;> ring

/-- At an inner turn inside one parent rail, the gap to a passing track is
at least ten child radii, before the two tube widths are subtracted. This
allows independent offsets and independent longitudinal parameters. -/
theorem inner_turn_rail_gap (g : Regime) (k j m : ℕ) (P : Port) (hP : Isometry P)
    (plane side low pass : ℝ) (f h : Signs) (hs : side^2=1)
    (hl : low = -10 ∨ low = 0) (ho : |pass| ≤ 10)
    (hn : m ≠ j ∨ (low = -10 ∧ pass = 10) ∨ (low = 0 ∧ pass = -10))
    (x : ℝ) (v w : Space 2) (t : Set.Icc (0:ℝ) 1) :
    10*radius g (k+1)-‖v‖-‖w‖ ≤ dist
      (xyz ((roundBend P plane side (4*radius g (k+1)) (point g k j low) (point g k j (low+10))
        f (flip f 0)).run v t)) (xyz (x,P (slot (point g k m pass) h w))) := by
  have hrad := radius_pos g (k+1)
  have hd : ‖point g k j (low+10)-point g k j low‖ = 10*radius g (k+1) := by
    rw [← dist_eq_norm]
    simpa [point,show low+10-low = 10 by ring] using
      gridPoint_same (width g k) hrad.le (snake (width g k) j) (low+10) low
  have hpq : point g k j low ≠ point g k j (low+10) := by
    intro e; rw [e,sub_self,norm_zero] at hd; linarith
  apply centered_turn_gap P hP _ _ _ _ _ _ _ 0 (by positivity) hs hpq (by linarith)
  · intro i hi; fin_cases i <;> simp_all [point,gridPoint]
  · intro a ha
    rw [blend_in_cell]
    rcases hn with hne|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hbound : |(1-a)*low+a*(low+10)| ≤ 10 := by
        rcases hl with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith [ha.1,ha.2]
      apply le_trans (by linarith : 10*radius g (k+1) ≤ 20*radius g (k+1))
      exact gridPoint_separated (fun he ↦ hne.symm (snake_injective (width_pos ..) he)) _
        hrad.le hbound ho
    · by_cases hm : j=m
      · subst m; rw [point,gridPoint_same _ hrad.le]
        apply mul_le_mul_of_nonneg_right _ hrad.le
        exact (by linarith [ha.2] : 10 ≤ -((1-a)*(-10)+a*(-10+10)-10)).trans (neg_le_abs _)
      · apply le_trans (by linarith : 10*radius g (k+1) ≤ 20*radius g (k+1))
        exact gridPoint_separated (fun he ↦ hm (snake_injective (width_pos ..) he)) _ hrad.le
          (abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩) ho
    · by_cases hm : j=m
      · subst m; rw [point,gridPoint_same _ hrad.le]
        apply mul_le_mul_of_nonneg_right _ hrad.le
        exact (by linarith [ha.1] : 10 ≤ (1-a)*0+a*(0+10)-(-10)).trans (le_abs_self _)
      · apply le_trans (by linarith : 10*radius g (k+1) ≤ 20*radius g (k+1))
        exact gridPoint_separated (fun he ↦ hm (snake_injective (width_pos ..) he)) _ hrad.le
          (abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩) ho

end Shortcut.Tube
