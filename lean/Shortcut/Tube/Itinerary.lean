/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction
public import Shortcut.Tree.Limit

/-! # The outer itinerary of the actual rounded stage paths

A continuous scalar clock is constant on longitudinal passes, advances by two
on each fresh bend, and reverses with the recursive backward traversals.
Its odd levels record the two alternating turnaround planes.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.Itinerary
open Set
open scoped unitInterval

private theorem trans_rel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {a b c : Y} {p : Path x y} {q : Path y z} {f : Path a b} {g : Path b c}
    {R : X → Y → Prop} (hp : ∀ t, R (p t) (f t)) (hq : ∀ t, R (q t) (g t)) :
    ∀ t, R ((p.trans q) t) ((f.trans g) t) := by
  intro t
  simp only [Path.trans_apply]
  split <;> first | exact hp _ | exact hq _

private theorem trans_all {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} {R : X → Prop} (hp : ∀ t, R (p t)) (hq : ∀ t, R (q t)) :
    ∀ t, R ((p.trans q) t) := by
  intro t
  rw [Path.trans_apply]
  split <;> first | exact hp _ | exact hq _

private theorem rod_range {A B} (l : Rod A B) (x y : ℝ) (v : Space 2) {lo hi : ℝ}
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    ∀ t, ((l.run x y v) t).1 ∈ Icc lo hi := by
  cases l with
  | line =>
    intro t
    simp only [Rod.run, Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (t:ℝ)) * x + (t:ℝ)*y ∈ Icc lo hi
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr t.2.2),
      mul_nonneg (sub_nonneg.mpr hy.1) t.2.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr t.2.2),
        mul_nonneg (sub_nonneg.mpr hy.2) t.2.1]⟩

private theorem bend_mid (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs) :
    (((roundBend P plane side rad p q f g).run 0)
      ⟨1/2, by constructor <;> norm_num⟩).1 = plane := by
  have mid {x y z : Cylinder} (f : Path x y) (g : Path y z) :
      (f.trans g) ⟨1/2, by constructor <;> norm_num⟩ = y := by
    rw [Path.trans_apply, dite_eq_left (by norm_num)]
    convert f.target using 2
    ext
    norm_num
  have zero : signedVec f 0 = 0 := norm_eq_zero.mp (by rw [norm_signedVec,norm_zero])
  let x := plane-side*rad
  let d := ‖q-p‖⁻¹ • (q-p)
  let r := rad-inner ℝ (signedVec f 0) d
  let z := slot p f 0
  let w := slot q g 0
  let enter := quarter x side r z d
  let middle := Path.segment (x+side*r,z+r • d) (x+side*r,w+r • (-d))
  let leave := quarter x side r w (-d)
  change (((enter.trans middle).trans leave.symm) ⟨1/2,_⟩).1 = plane
  rw [mid]
  simp [x,r,zero]

/-- Uniform side and central-band invariants for old bends, including all offsets
needed by a later substitution. -/
private def BendIn {A B} (s : ℝ) (V : Set ℝ) (b : Bend A B) : Prop :=
  b.station ∈ V ∧ ∀ v : Space 2, ‖v‖ ≤ s → ∀ t, (b.run v t).1 ∈ V

private def Good {L : Port → Port → Type} (leaf : ∀ {A B}, L A B → Prop)
    (s : ℝ) (left right : Set ℝ) {A B} : Sweep L A B → Prop
  | .one l => leaf l
  | .three f r m l z => Good leaf s left right f ∧ BendIn s right r ∧ Good leaf s left right m ∧
    BendIn s left l ∧ Good leaf s left right z

private def central := Icc (0.30 : ℝ) 0.70
private def goodInner (s : ℝ) {A B} (l : Inner A B) :=
  Good (fun _ => True) s central central l
private def goodOuter (s : ℝ) {A B} (l : Outer A B) :=
  Good (fun i => goodInner s i) s (Iic 0.40) (Ici 0.60) l

private theorem good_subst {L J : Port → Port → Type} {s s' : ℝ} {left right : Set ℝ}
    {ok : ∀ {A B}, L A B → Prop} {ok' : ∀ {A B}, J A B → Prop}
    (p q : Port) (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    (hp : ∀ v, ‖v‖ ≤ s' → ‖p v‖ ≤ s) (hq : ∀ v, ‖v‖ ≤ s' → ‖q v‖ ≤ s)
    (hl : ∀ {A B} (l : L A B), ok l → Good ok' s' left right (lift l))
    {A B} (t : Sweep L A B) (ht : Good ok s left right t) :
    Good ok' s' left right (t.subst p q lift) := by
  induction t with
  | one l => exact hl l ht
  | three f r m l z hf hm hz =>
    obtain ⟨fa,ra,ma,la,za⟩ := ht
    exact ⟨hf fa,⟨ra.1, fun v hv => ra.2 _ (hq v hv)⟩,hm ma,
      ⟨la.1, fun v hv => la.2 _ (hp v hv)⟩,hz za⟩

private theorem label_bound (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1)
    (off : ℝ) (ho : |off| ≤ 10) (v : Space 2) (hv : ‖v‖ ≤ radius g (k+1)) :
    ‖label g k j off v‖ ≤ radius g k := by
  have hp := gridPoint_inside g k j hj ho
  have h := norm_add_le (point g k j off) (signedVec (trackSigns (width g k) j) v)
  change ‖point g k j off + signedVec _ v‖ ≤ _
  rw [norm_signedVec] at h
  change ‖point g k j off‖ < _ at hp
  linarith [radius_contract g k, radius_pos g (k+1)]

private theorem thin (g : Regime) (k : ℕ) : radius g k ≤ 1/10000 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => linarith [radius_contract g k,radius_pos g (k+1)]

private theorem newBend {V : Set ℝ} (P : Port) (plane side s : ℝ) (p q : Space 2) (f g : Signs)
    (hs : 0 < s) (hside : |side| ≤ 1) (sub : Icc (plane-9*s) (plane+9*s) ⊆ V) :
    BendIn s V (roundBend P plane side (4*s) p q f g) := by
  refine ⟨sub ?_,fun v hv t => sub ?_⟩
  · change plane - 9*s ≤ plane-side*(4*s) ∧ plane-side*(4*s) ≤ plane+9*s
    have hb := abs_le.mp hside
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) hs.le, mul_nonneg (sub_nonneg.mpr hb.1) hs.le]
  · let R := 100000*s + 3*‖p‖ + 3*‖q‖
    obtain ⟨_,_,_,e⟩ := roundBend_region P plane side s R p q f g hs
      (by dsimp [R]; linarith [norm_nonneg p,norm_nonneg q]) hside
      (by dsimp [R]; linarith [norm_nonneg p,norm_nonneg q])
      (by dsimp [R]; linarith [norm_nonneg p,norm_nonneg q]) hv (mem_range_self t)
    exact ⟨by linarith [(abs_le.mp e).1],by linarith [(abs_le.mp e).2]⟩

private theorem innerPass_good (g : Regime) (k j : ℕ) {A B} (l : Inner A B)
    (hj : j < 2*multiplicity g k+1) (hl : goodInner (radius g k) l) :
    goodInner (radius g (k+1)) (innerPass g k j l) := by
  apply good_subst _ _ _ (label_bound g k j hj _ (by norm_num))
    (label_bound g k j hj _ (by norm_num)) _ l hl
  intro A B r _
  cases r with
  | line =>
    have po := planes_order k
    have bound := thin g (k+1)
    have cmin : 0.31 ≤ c (k+1) := by
      unfold c; have := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) (n := k+1)
      linarith
    have cmax := po.2.2.2.2.2.2.1
    have dc : d (k+1) = 1-c (k+1) := rfl
    refine ⟨trivial,newBend _ _ _ _ _ _ _ _ (radius_pos ..) (by norm_num) ?_,
      trivial,newBend _ _ _ _ _ _ _ _ (radius_pos ..) (by norm_num) ?_,trivial⟩
    all_goals intro z hz; change 0.30 ≤ z ∧ z ≤ 0.70; constructor <;> linarith [hz.1,hz.2]

private theorem snake_good (g : Regime) (k : ℕ) {A B} (l : Inner A B)
    (hl : goodInner (radius g k) l) (m j : ℕ) (hj : j+2*m < 2*multiplicity g k+1) :
    goodOuter (radius g (k+1)) (snakePass g k l m j) := by
  induction m generalizing j with
  | zero => exact innerPass_good g k j l (by omega) hl
  | succ m ih =>
    unfold snakePass
    have bound := thin g (k+1)
    have low := (planes_order k).2.2.1
    have high : (0.70 : ℝ) < b (k+1) := by unfold b; linarith
    refine ⟨innerPass_good g k j l (by omega) hl,
      newBend _ _ _ _ _ _ _ _ (radius_pos ..) (by norm_num) ?_,
      innerPass_good g k (j+1) l (by omega) hl,
      newBend _ _ _ _ _ _ _ _ (radius_pos ..) (by norm_num) ?_, ih _ (by omega)⟩
    · intro z hz; change 0.60 ≤ z; linarith [hz.1]
    · intro z hz; change z ≤ 0.40; linarith [hz.2]

private theorem stages_good (g : Regime) (k : ℕ) :
    goodOuter (radius g k) (stages g k).itinerary := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact good_subst _ _ _ (label_bound g k 0 (by omega) _ (by norm_num))
      (label_bound g k _ (by rw [lastIndex_eq]; omega) _ (by norm_num))
      (fun l hl => snake_good g k l hl _ 0 (by omega)) _ ih

private theorem inner_range {A B} (l : Inner A B) {s : ℝ} (hl : goodInner s l)
    (x y : ℝ) (v : Space 2) (hv : ‖v‖ ≤ s) {lo hi : ℝ}
    (sub : central ⊆ Icc lo hi) (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    ∀ t, ((l.run Rod.run x y v) t).1 ∈ Icc lo hi := by
  induction l generalizing x y with
  | one r => exact rod_range r x y v hx hy
  | three f r m l z hf hm hz =>
    obtain ⟨fa,ra,ma,la,za⟩ := hl
    apply trans_all (R := fun z : Cylinder => z.1 ∈ Icc lo hi)
    · apply trans_all (R := fun z : Cylinder => z.1 ∈ Icc lo hi)
      · apply trans_all (R := fun z : Cylinder => z.1 ∈ Icc lo hi)
        · apply trans_all (R := fun z : Cylinder => z.1 ∈ Icc lo hi)
          · exact hf fa _ _ hx (sub ra.1)
          · exact fun t => sub (ra.2 v hv t)
        · exact fun t => hm ma _ _ (sub la.1) (sub ra.1) (unitInterval.symm t)
      · exact fun t => sub (la.2 v hv t)
    · exact hz za _ _ (sub la.1) hy

private abbrev S (reg : Regime) (k : ℕ) := radius reg (k+1)
private abbrev low (reg : Regime) (k : ℕ) := a (k+1) - 10*S reg k
private abbrev high (reg : Regime) (k : ℕ) := b (k+1) + 10*S reg k
private abbrev score (j : ℕ) : ℝ := 2*(j : ℝ)

/-- On a crossing, the clock goes between 0 and four times the multiplicity.
The odd levels alternate between the high and low turnaround planes. -/
private def Law (reg : Regime) (k : ℕ) (z : Cylinder) (s : ℝ) : Prop :=
  (z.1 ≤ low reg k → s = 0) ∧ (high reg k ≤ z.1 → s = score (2*(multiplicity reg k))) ∧
    ∀ i : ℕ, (s = 4*(i:ℝ)+1 → b (k+1) ≤ z.1) ∧ (s = 4*(i:ℝ)+3 → z.1 ≤ a (k+1))

private theorem flatLaw (reg : Regime) (k j : ℕ) (z : Cylinder) (hl : z.1 ≤ low reg k → j = 0)
    (hh : high reg k ≤ z.1 → j = 2*(multiplicity reg k)) : Law reg k z (score j) := by
  refine ⟨fun h => by simp [hl h],fun h => by rw [hh h],fun i => ⟨?_,?_⟩⟩
  · intro h; unfold score at h; have eq : 2*j = 4*i+1 := by exact_mod_cast h
    omega
  · intro h; unfold score at h; have eq : 2*j = 4*i+3 := by exact_mod_cast h
    omega

private theorem edgeLaw {A B : Port} (reg : Regime) (k j : ℕ) (bnd : Bend A B)
    (inside : ∀ t, low reg k < (bnd.run 0 t).1 ∧ (bnd.run 0 t).1 < high reg k)
    (hit : ∀ i : ℕ,
      (2*j+1 = 4*i+1 → b (k+1) ≤ (bnd.run 0 ⟨1/2, by constructor <;> norm_num⟩).1) ∧
      (2*j+1 = 4*i+3 → (bnd.run 0 ⟨1/2, by constructor <;> norm_num⟩).1 ≤ a (k+1))) :
    ∀ t, Law reg k (bnd.run 0 t) (Path.segment (score j) (score (j+1)) t) := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  have calcP : Path.segment (score j) (score (j+1)) t = 2*(j:ℝ)+2*(t:ℝ) := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1-(t:ℝ))*(2*(j:ℝ))+(t:ℝ)*(2*((j+1:ℕ):ℝ)) = _
    push_cast; ring
  have odd (i : ℕ) (e : 2*(j:ℝ)+2*(t:ℝ) = ((2*i+1:ℕ):ℝ)) :
      2*j+1 = 2*i+1 ∧ t = ⟨1/2, by constructor <;> norm_num⟩ := by
    have l : 2*j ≤ 2*i+1 := by exact_mod_cast (show (2:ℝ)*j ≤ ((2*i+1:ℕ):ℝ) by linarith)
    have h : 2*i+1 ≤ 2*j+2 := by exact_mod_cast (show ((2*i+1:ℕ):ℝ) ≤ 2*(j:ℝ)+2 by linarith)
    have eq : 2*j+1 = 2*i+1 := by omega
    refine ⟨eq,Subtype.ext ?_⟩
    rw [←eq] at e
    push_cast at e
    change (t:ℝ)=1/2; linarith
  rw [calcP]
  refine ⟨fun h => ((inside t).1.not_ge h).elim,fun h => ((inside t).2.not_ge h).elim,?_⟩
  intro i
  constructor
  · intro e
    obtain ⟨eq,rfl⟩ := odd (2*i) (by push_cast; linarith)
    exact (hit i).1 (by omega)
  · intro e
    obtain ⟨eq,rfl⟩ := odd (2*i+1) (by push_cast; linarith)
    exact (hit i).2 (by omega)

private theorem inner_extremes (reg : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : goodInner (S reg k) l)
    (x y : ℝ) (t : unitInterval) :
    (((l.run Rod.run x y 0 t).1 ≤ low reg k) → x ≤ low reg k ∨ y ≤ low reg k) ∧
    ((high reg k ≤ (l.run Rod.run x y 0 t).1) → high reg k ≤ x ∨ high reg k ≤ y) := by
  have hb := inner_range l hl x y 0 (by simpa using (radius_pos reg (k+1)).le)
    (lo := min (min x y) 0.30) (hi := max (max x y) 0.70)
    (Icc_subset_Icc (min_le_right ..) (le_max_right ..))
    ⟨(min_le_left ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_left ..)⟩
    ⟨(min_le_left ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_left ..)⟩ t
  have lo := (planes_order k).2.2.1
  have hi := (planes_order k).2.2.2.2.2.2.2.2.2.2.1
  have sp := radius_pos reg (k+1)
  constructor
  · intro e; by_contra! bad
    exact ((lt_min (lt_min bad.1 bad.2) (by dsimp [low,S]; linarith)).trans_le hb.1).not_ge e
  · intro e; by_contra! bad
    exact (hb.2.trans_lt (max_lt (max_lt bad.1 bad.2) (by dsimp [high,S,b]; unfold b at *; linarith))).not_ge e

/-- Paint the suffix starting at the even cell `j`. The clock advances by
two per bend and remains constant on the intervening inner sweeps. -/
private theorem paintSnake (reg : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : goodInner (radius reg k) l)
    (m j : ℕ) (hj : j+2*m = 2*(multiplicity reg k)) (jeven : Even j) (x y : ℝ)
    (hx : x < high reg k) (hy : low reg k < y) (entry : j ≠ 0 → low reg k < x) :
    ∃ clock : Path (score j) (score (lastIndex m j)),
      ∀ t, Law reg k ((snakePass reg k l m j).run (fun p => p.run Rod.run) x y 0 t) (clock t) := by
  have order := (planes_order k).2.2.1
  have br : 0.70 < b (k+1) := by unfold b; linarith
  have sp := radius_pos reg (k+1)
  induction m generalizing j x y with
  | zero =>
    refine ⟨Path.refl _,fun t => flatLaw reg _ _ _ ?_ ?_⟩
    have hI := inner_extremes reg k _ (innerPass_good reg k j l (by omega) hl) x y t
    · intro e
      by_contra ne
      exact (hI.1 e).elim (entry ne).not_ge hy.not_ge
    · intro _; omega
  | succ m ih =>
    let R := roundBend B (b (k+1)) 1 (4*S reg k) (point reg k j 10) (point reg k (j+1) 10)
      (trackSigns (width reg k) j) (trackSigns (width reg k) (j+1))
    let L := roundBend A (a (k+1)) (-1) (4*S reg k) (point reg k (j+1) (-10)) (point reg k (j+2) (-10))
      (trackSigns (width reg k) (j+1)) (trackSigns (width reg k) (j+2))
    have rr : R.station = b (k+1)-4*S reg k := by simp [R,roundBend]
    have ll : L.station = a (k+1)+4*S reg k := by simp [L,roundBend]
    have thin' := thin reg (k+1)
    have inR : BendIn (S reg k) (Ioo (low reg k) (high reg k)) R := by
      apply newBend _ _ _ _ _ _ _ _ sp (by norm_num)
      intro z hz; change low reg k < z ∧ z < high reg k
      dsimp [low, high,S] at *; constructor <;> linarith [hz.1,hz.2]
    have inL : BendIn (S reg k) (Ioo (low reg k) (high reg k)) L := by
      apply newBend _ _ _ _ _ _ _ _ sp (by norm_num)
      intro z hz; change low reg k < z ∧ z < high reg k
      dsimp [low,high,S] at *; constructor <;> linarith [hz.1,hz.2]
    obtain ⟨tail,tailOK⟩ := ih (j+2) (by omega) (jeven.add (by decide)) L.station y inL.1.2 hy
      (fun _ => inL.1.1)
    let cR := Path.segment (score j) (score (j+1))
    let cL := Path.segment (score (j+1)) (score (j+2))
    refine ⟨((((Path.refl _).trans cR).trans (Path.refl _)).trans cL).trans tail,?_⟩
    apply trans_rel _ tailOK
    apply trans_rel
    · apply trans_rel
      · apply trans_rel
        · intro t
          have hI := inner_extremes reg k _ (innerPass_good reg k j l (by omega) hl) x R.station t
          apply flatLaw
          · intro e; by_contra ne; exact (hI.1 e).elim (entry ne).not_ge inR.1.1.not_ge
          · intro e; exact ((hI.2 e).elim hx.not_ge inR.1.2.not_ge).elim
        · apply edgeLaw reg _ _ R (inR.2 0 (by simpa using sp.le))
          intro i
          obtain ⟨d,hd⟩ := jeven
          exact ⟨fun _ => (bend_mid ..).ge,fun e => by omega⟩
      · intro t
        have hI := inner_extremes reg k _ (innerPass_good reg k (j+1) l (by omega) hl)
          L.station R.station (unitInterval.symm t)
        exact flatLaw reg _ _ _ (fun e => ((hI.1 e).elim inL.1.1.not_ge inR.1.1.not_ge).elim)
          (fun e => ((hI.2 e).elim inL.1.2.not_ge inR.1.2.not_ge).elim)
    · apply edgeLaw reg _ _ L (inL.2 0 (by simpa using sp.le))
      intro i
      obtain ⟨d,hd⟩ := jeven
      exact ⟨fun e => by omega,fun _ => (bend_mid ..).le⟩

/-- Inherited forward and backward subpaths use the same clock in opposite
directions. The inherited turn paths stay on their respective sides. -/
private theorem paintAdvance (reg : Regime) (k : ℕ) {A B} (t : Outer A B) (ht : goodOuter (radius reg k) t)
    (x y : ℝ) (hx : x ≤ 0.40) (hy : 0.60 ≤ y) :
    ∃ clock : Path (0:ℝ) (score (2*(multiplicity reg k))),
      ∀ u, Law reg k (((t.subst _ _ (fun l => snakePass reg k l (multiplicity reg k) 0)).run
        (fun l => l.run Rod.run) x y 0 u)) (clock u) := by
  have hLo : low reg k < 0.30 := by
    have := (planes_order k).2.2.1
    have := radius_pos reg (k+1)
    unfold low S; linarith
  have hHi : 0.70 < high reg k := by
    have := (planes_order k).2.2.1
    have := radius_pos reg (k+1)
    unfold high S b; linarith
  induction t generalizing x y with
  | one l =>
    obtain ⟨f,hf⟩ := paintSnake reg k l ht (multiplicity reg k) 0 (by omega) (by decide) x y
      (by linarith) (by linarith) (by simp)
    have eq : score (lastIndex (multiplicity reg k) 0) = score (2*(multiplicity reg k)) := by rw [lastIndex_eq,zero_add]
    exact ⟨f.cast (by norm_num) eq.symm, hf⟩
  | three t r m l z ih₁ ih₂ ih₃ =>
    obtain ⟨tOK,rOK,mOK,lOK,zOK⟩ := ht
    obtain ⟨f,hf⟩ := ih₁ tOK x r.station hx rOK.1
    obtain ⟨g,hg⟩ := ih₂ mOK l.station r.station lOK.1 rOK.1
    obtain ⟨h,hh⟩ := ih₃ zOK l.station y lOK.1 hy
    let f₁ := f.trans (Path.refl _)
    let f₂ := f₁.trans g.symm
    let f₃ := f₂.trans (Path.refl _)
    refine ⟨f₃.trans h,?_⟩
    apply trans_rel _ hh
    apply trans_rel
    · apply trans_rel
      · apply trans_rel hf
        intro a
        have hv := label_bound reg k (lastIndex (multiplicity reg k) 0) (by rw [lastIndex_eq]; omega)
          10 (by norm_num) 0 (by simpa using (radius_pos reg (k+1)).le)
        have ax := rOK.2 _ hv a
        apply flatLaw reg k (2*(multiplicity reg k))
        · intro e
          change (r.run ((label reg k (lastIndex (multiplicity reg k) 0) 10) 0) a).1 ≤ low reg k at e
          exact False.elim ((show (0.30:ℝ) < 0.60 by norm_num).not_ge (ax.trans (e.trans hLo.le)))
        · intro _; rfl
      · exact fun a => hg (unitInterval.symm a)
    · intro a
      have hv := label_bound reg k 0 (by omega) (-10) (by norm_num) 0
        (by simpa using (radius_pos reg (k+1)).le)
      have ax := lOK.2 _ hv a
      let Z := l.run ((label reg k 0 (-10)) 0) a
      have side : Z.1 < high reg k := (show Z.1 ≤ 0.40 from ax).trans_lt
        ((show (0.40:ℝ) < 0.70 by norm_num).trans hHi)
      change Law reg k Z 0
      simpa only [score,Nat.cast_zero,mul_zero] using
        flatLaw reg k 0 Z (fun _ => rfl) (fun e => (side.not_ge e).elim)

/-- First coordinate of the actual stage centerline in its unit-interval
parameter, extended constantly outside the parameter domain. -/
def stageAxisFor (reg : Regime) (k : ℕ) (t : ℝ) : ℝ := ((stagePath reg k 0).extend t) 0

private theorem stageClock (reg : Regime) (k : ℕ) : ∃ F : ℝ → ℝ, Continuous F ∧
    ∀ t ∈ Icc (0:ℝ) 1,
      (stageAxisFor reg (k+1) t ≤ low reg k → F t = 0) ∧ (high reg k ≤ stageAxisFor reg (k+1) t → F t = score (2*(multiplicity reg k))) ∧
      ∀ i : ℕ, (F t = 4*(i:ℝ)+1 → b (k+1) ≤ stageAxisFor reg (k+1) t) ∧
        (F t = 4*(i:ℝ)+3 → stageAxisFor reg (k+1) t ≤ a (k+1)) := by
  obtain ⟨f,hf⟩ := paintAdvance reg k _ (stages_good reg k) 0 1 (by norm_num) (by norm_num)
  refine ⟨f.extend,f.continuous_extend,fun t ht => ?_⟩
  simp only [stageAxisFor, Path.extend_apply _ ht]
  exact hf ⟨t,ht⟩

/-- Ordered first hits of levels of a continuous scalar parameter. -/
private theorem sample {F : ℝ → ℝ} (hf : Continuous F) {s t : ℝ} (st : s ≤ t) :
    ∃ T : Icc (F s) (F t) → ℝ, Monotone T ∧
      ∀ z, T z ∈ Icc s t ∧ F (T z) = z := by
  have pick (z : Icc (F s) (F t)) :
      ∃ a, IsLeast (Icc s t ∩ F ⁻¹' {z.val}) a := by
    have hcomp : IsCompact (Icc s t ∩ F ⁻¹' {z.val}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc st hf.continuousOn z.2
    exact hcomp.exists_isLeast ⟨a,ha,he⟩
  choose T hT using pick
  refine ⟨T,?_,fun z => ⟨(hT z).1.1,(hT z).1.2⟩⟩
  intro z w zw
  have hw : F (T w) = w := (hT w).1.2
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (hT w).1.1.1 hf.continuousOn
    (show z.val ∈ Icc (F s) (F (T w)) from ⟨z.2.1,hw ▸ zw⟩)
  exact ((hT z).2 ⟨⟨ha.1,ha.2.trans (hT w).1.1.2⟩,he⟩).trans ha.2

private theorem pass_list {M : ℕ} {F : ℝ → ℝ} (hf : Continuous F) {s t : ℝ} (st : s ≤ t)
    (src : F s = 0) (dst : F t = score (2*M)) (Left Right : ℝ → Prop)
    (hs : Left s) (ht : Right t)
    (marker : ∀ z ∈ Icc s t, ∀ i : ℕ, i < M →
      (F z = 4*(i:ℝ)+1 → Right z) ∧ (F z = 4*(i:ℝ)+3 → Left z)) :
    ∃ P : List Tree.Segment, P.length = M+1 ∧ P.Pairwise (fun a b => a.2 ≤ b.1) ∧
      ∀ J ∈ P, Tree.Inside J (s,t) ∧ J.1 ≤ J.2 ∧ Left J.1 ∧ Right J.2 := by
  obtain ⟨T,mono,hit⟩ := sample hf st
  let a (i : Fin (M+1)) (h : i.val ≠ 0) : Icc (F s) (F t) :=
    ⟨4*(i.val:ℝ)-1,by
      rw [src,dst]; change 0 ≤ _ ∧ _ ≤ 2*((2*M:ℕ):ℝ); push_cast
      have h1 : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      have h2 : (i.val:ℝ) ≤ M := by exact_mod_cast (show i.val ≤ M by omega)
      constructor <;> linarith⟩
  let b (i : Fin (M+1)) (h : i.val ≠ M) : Icc (F s) (F t) :=
    ⟨4*(i.val:ℝ)+1,by
      rw [src,dst]; change 0 ≤ _ ∧ _ ≤ 2*((2*M:ℕ):ℝ); push_cast
      have h1 : (i.val:ℝ)+1 ≤ M := by exact_mod_cast (show i.val+1 ≤ M by omega)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
  let U (i : Fin (M+1)) := if h : i.val = 0 then s else T (a i h)
  let V (i : Fin (M+1)) := if h : i.val = M then t else T (b i h)
  have up (i) : U i ∈ Icc s t ∧ Left (U i) := by
    dsimp only [U]
    split
    · exact ⟨left_mem_Icc.mpr st,hs⟩
    · rename_i hn
      have ha := hit (a i hn)
      refine ⟨ha.1,(marker _ ha.1 (i.val-1) (by omega)).2 ?_⟩
      rw [ha.2]
      change 4*(i.val:ℝ)-1 = _
      rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; push_cast; ring
  have vp (i) : V i ∈ Icc s t ∧ Right (V i) := by
    dsimp only [V]
    split
    · exact ⟨right_mem_Icc.mpr st,ht⟩
    · rename_i hn
      have hb := hit (b i hn)
      exact ⟨hb.1,(marker _ hb.1 i.val (by omega)).1 hb.2⟩
  let J (i : Fin (M+1)) : Tree.Segment := (U i,V i)
  refine ⟨List.ofFn J,List.length_ofFn, List.pairwise_ofFn.mpr ?_,
    List.forall_mem_ofFn_iff.mpr (fun i => ⟨⟨(up i).1.1,(vp i).1.2⟩,?_,(up i).2,(vp i).2⟩)⟩
  · intro i j hij
    have h1 : i.val ≠ M := by omega
    have h2 : j.val ≠ 0 := by omega
    change V i ≤ U j
    simp only [V,U,dite_eq_right h1,dite_eq_right h2]
    apply mono
    change 4*(i.val:ℝ)+1 ≤ 4*(j.val:ℝ)-1
    have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith
  · change U i ≤ V i
    by_cases e : i.val = 0
    · simpa only [U,dite_eq_left e] using (vp i).1.1
    by_cases d : i.val = M
    · simpa only [V,dite_eq_left d] using (up i).1.2
    simp only [U,V,dite_eq_right e,dite_eq_right d]
    apply mono
    change 4*(i.val:ℝ)-1 ≤ 4*(i.val:ℝ)+1
    linarith

/-- The ordered outer passes of the actual stage centerline in either scale
regime, on every qualifying parameter interval in either orientation. -/
theorem outer_itinerary (reg : Regime) (k : ℕ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (st : s ≤ t) (cross : Tree.Across ((a k + 20*radius reg k) + 20*radius reg (k+1)) ((b k - 20*radius reg k) - 20*radius reg (k+1))
      (stageAxisFor reg (k+1) s) (stageAxisFor reg (k+1) t)) :
    ∃ P : List Tree.Segment, P.length = multiplicity reg k + 1 ∧ P.Pairwise (fun a b => a.2 ≤ b.1) ∧
      ∀ J ∈ P, Tree.Inside J (s,t) ∧ J.1 ≤ J.2 ∧
        Tree.Across (a (k+1)) (b (k+1)) (stageAxisFor reg (k+1) J.1) (stageAxisFor reg (k+1) J.2) := by
  obtain ⟨F,hF,mark⟩ := stageClock reg k
  have cl : a k + 20*radius reg k + 20*radius reg (k+1) ≤ a (k+1) - 10*radius reg (k+1) ∧
      b (k+1)+10*radius reg (k+1) ≤ b k - 20*radius reg k - 20*radius reg (k+1) := by
    have hc := (plane_clearance reg k).1
    have hs := radius_contract reg k
    have hp := radius_pos reg (k+1)
    unfold b
    constructor <;> linarith
  have sub := Icc_subset_Icc hs.1 ht.2
  have sp := radius_pos reg (k+1)
  let L (x : ℝ) := stageAxisFor reg (k+1) x ≤ a (k+1)
  let H (x : ℝ) := b (k+1) ≤ stageAxisFor reg (k+1) x
  rcases cross with e|e
  · have ls := e.1.trans cl.1
    have rt := cl.2.trans e.2
    obtain ⟨P,len,ord,good⟩ := pass_list hF st ((mark s hs).1 ls) ((mark t ht).2.1 rt)
      L H (by dsimp [L]; linarith) (by dsimp [H]; linarith)
      (fun z hz i _ => (mark z (sub hz)).2.2 i)
    exact ⟨P,len,ord,fun J hJ => ⟨(good J hJ).1,(good J hJ).2.1,Or.inl (good J hJ).2.2⟩⟩
  · have lt' := e.1.trans cl.1
    have rs := cl.2.trans e.2
    let G := fun z => score (2*(multiplicity reg k)) - F z
    have checks (z) (hz : z ∈ Icc s t) (i : ℕ) (hi : i<(multiplicity reg k)) :
        (G z = 4*(i:ℝ)+1 → L z) ∧ (G z = 4*(i:ℝ)+3 → H z) := by
      have hm := (mark z (sub hz)).2.2 ((multiplicity reg k)-(i+1))
      dsimp only [G,score]
      rw [Nat.cast_sub hi, Nat.cast_succ] at hm
      push_cast
      constructor
      · intro e; apply hm.2; linarith
      · intro e; apply hm.1; linarith
    obtain ⟨P,len,ord,good⟩ := pass_list (F := G) (continuous_const.sub hF) st
      (by simp [G,(mark s hs).2.1 rs]) (by simp [G,(mark t ht).1 lt'])
      H L (by dsimp [H]; linarith) (by dsimp [L]; linarith) checks
    exact ⟨P,len,ord,fun J hJ => ⟨(good J hJ).1,(good J hJ).2.1,Or.inr ⟨(good J hJ).2.2.2,(good J hJ).2.2.1⟩⟩⟩

/-- Fixed-scale centerline height for the fixed-axis constructor. -/
abbrev stageAxis := stageAxisFor .fixed

/-- The fixed regime supplies exactly 500001 passes. -/
theorem fixed_outer_itinerary (k : ℕ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (st : s ≤ t) (cross : Tree.Across (Tree.leftWall k + 20*radius .fixed (k+1)) (Tree.rightWall k - 20*radius .fixed (k+1))
      (stageAxis (k+1) s) (stageAxis (k+1) t)) :
    ∃ P : List Tree.Segment, P.length = 500001 ∧ P.Pairwise (fun a b => a.2 ≤ b.1) ∧
      ∀ J ∈ P, Tree.Inside J (s,t) ∧ J.1 ≤ J.2 ∧
        Tree.Across (a (k+1)) (b (k+1)) (stageAxis (k+1) J.1) (stageAxis (k+1) J.2) :=
  outer_itinerary .fixed k hs ht st cross

/-- Instantiate the fixed-axis interface using the actual centerline. The
remaining inputs are the tube projection and its global short-chord estimate. -/
def fixedAxisOfProjection {X : Type*} [PseudoMetricSpace X] (K : Set X) (height : X → ℝ)
    (k : ℕ) (θ : X → ℝ) (cont : ContinuousOn θ K) (ran : MapsTo θ K (Icc 0 1))
    (sep : ∀ z ∈ K, ∀ w ∈ K, edist z w < Tree.bigRadius k → ∀ t ∈ uIcc (θ z) (θ w),
      |stageAxis (k+1) t - height w| ≤ 20 * radius .fixed (k+1)) : Tree.FixedAxis K height k where
  length := 1
  project := θ
  axis := stageAxis (k+1)
  continuous := cont
  range_project := ran
  separation := sep
  itinerary := fun _ hs _ ht st cross => fixed_outer_itinerary k hs ht st cross

end Shortcut.Tube.Itinerary
