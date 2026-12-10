/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction

/-! # Birth slabs of the turns in the actual recursive sweep -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

inductive TurnPlane | outerLeft | outerRight | innerLeft | innerRight
  deriving DecidableEq

def TurnPlane.atLevel : TurnPlane → ℕ → ℝ
  | .outerLeft => a
  | .outerRight => b
  | .innerLeft => c
  | .innerRight => d

def TurnPlane.side : TurnPlane → ℝ
  | .outerLeft | .innerLeft => -1
  | .outerRight | .innerRight => 1

/-- A bend is tagged by the level and the plane where its arcs were first made.
The station survives all later pulls, and the slab contains the enlarged disks
needed for the short-chord test. -/
structure BendTag {A B : Port} (g : Regime) (k : ℕ) (e : Bend A B) where
  level : ℕ
  plane : TurnPlane
  pos : 0 < level
  le_stage : level ≤ k
  station : e.station = plane.atLevel level - plane.side*(4*radius g level)
  slab : ∀ v : Space 2, ‖v‖ ≤ 7*radius g k/2 → ∀ t : I,
    |(e.run v t).1 - plane.atLevel level| ≤ 4*radius g level

private lemma pass_prop {X : Type*} [TopologicalSpace X] {x y z : X} {p : Path x y} {q : Path y z}
    {f : X → Prop} (hp : ∀ t, f (p t)) (hq : ∀ t, f (q t)) : ∀ t, f (p.trans q t) := by
  intro t
  simp only [Path.trans_apply]
  split <;> first | exact hp _ | exact hq _

theorem roundBend_wide_slab (P : Port) (plane side R : ℝ) (hR : 0<R) (hs : |side|=1)
    (p q : Space 2) (f g : Signs) (v : Space 2) (hv : ‖v‖ ≤ 7*R/2) :
    ∀ t : I, |((roundBend P plane side (4*R) p q f g).run v t).1-plane| ≤ 4*R := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let rad := 4*R - inner ℝ (signedVec f v) e
  let x := plane-side*(4*R)
  have he : ‖e‖ ≤ 1 := by
    by_cases hz : q-p = 0 <;> simp [e,hz,norm_smul]
  have hdot := (abs_real_inner_le_norm (signedVec f v) e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  rw [norm_signedVec] at hdot
  have hr : 0 ≤ rad ∧ rad ≤ 8*R := by
    dsimp [rad]
    constructor <;> linarith [(abs_le.mp hdot).1,(abs_le.mp hdot).2]
  have core (s : ℝ) (hs' : s ∈ Icc 0 1) : |x+side*rad*s-plane| ≤ 4*R := by
    rw [show x+side*rad*s-plane = side*(rad*s-4*R) by dsimp [x]; ring,abs_mul,hs,one_mul]
    exact abs_le.mpr ⟨by linarith [mul_nonneg hr.1 hs'.1],
      by linarith [mul_le_of_le_one_right hr.1 hs'.2]⟩
  have arc (u dir : Space 2) (t : I) : |((quarter x side rad u dir) t).1-plane| ≤ 4*R := by
    apply core
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_div_two_pos.le) ?_, Real.sin_le_one _⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) Real.pi_pos.le,Real.pi_pos]
  have flat (u w : Space 2) (t : I) : |((Path.segment (x+side*rad,u) (x+side*rad,w)) t).1-plane| ≤ 4*R := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    convert core 1 ⟨by norm_num,le_rfl⟩ using 1
    ring_nf
  let en := quarter x side rad (slot p f v) e
  let ex := quarter x side rad (slot q g v) (-e)
  let mid := Path.segment (x+side*rad,slot p f v+rad • e) (x+side*rad,slot q g v+rad • (-e))
  let test := fun z : Cylinder => |z.1-plane| ≤ 4*R
  have hen (t : I) : test (en t) := arc _ _ t
  have hex (t : I) : test (ex.symm t) := arc _ _ (unitInterval.symm t)
  have hmid (t : I) : test (mid t) := flat _ _ t
  exact pass_prop (f:=test) (pass_prop (f:=test) hen hmid) hex

private def freshTag (g : Regime) (k : ℕ) (pl : TurnPlane) (P : Port) (p q : Space 2) (f h : Signs) :
    BendTag g (k+1) (roundBend P (pl.atLevel (k+1)) pl.side (4*radius g (k+1)) p q f h) where
  level := k+1
  plane := pl
  pos := Nat.zero_lt_succ _
  le_stage := le_rfl
  station := rfl
  slab v hv := roundBend_wide_slab _ _ _ _ (radius_pos g (k+1)) (by cases pl <;> norm_num [TurnPlane.side]) _ _ _ _ v hv

private lemma label_small (g : Regime) (k j : ℕ) (off : ℝ) (hj : j < 2*multiplicity g k+1)
    (ho : |off| ≤ 10) {v : Space 2} (hv : ‖v‖ ≤ 7*radius g (k+1)/2) :
    ‖label g k j off v‖ ≤ 7*radius g k/2 := by
  have h := norm_add_le (point g k j off) (signedVec (trackSigns (width g k) j) v)
  rw [norm_signedVec] at h
  have hp : ‖point g k j off‖ < 36/100*radius g k := gridPoint_inside g k j hj ho
  change ‖point g k j off + _‖ ≤ _
  linarith [radius_pos g k, radius_contract g k]

def pullTag {g : Regime} {k : ℕ} {A B : Port} {e : Bend A B} (h : BendTag g k e)
    (p : Port) (hp : ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖p v‖ ≤ 7*radius g k/2) :
    BendTag g (k+1) (e.pull p) where
  level := h.level
  plane := h.plane
  pos := h.pos
  le_stage := h.le_stage.trans (Nat.le_succ _)
  station := h.station
  slab v hv := h.slab (p v) (hp v hv)

/-- Recursively tests every bend and every leaf in a sweep. -/
def Sweep.Tagged {J : Port → Port → Type} (g : Regime) (k : ℕ)
    (leaf : ∀ {A B}, J A B → Prop) {A B} : Sweep J A B → Prop
  | .one l => leaf l
  | .three a r b l c => a.Tagged g k leaf ∧ Nonempty (BendTag g k r) ∧ b.Tagged g k leaf ∧
      Nonempty (BendTag g k l) ∧ c.Tagged g k leaf

private theorem tagged_subst {g : Regime} {k : ℕ} {L J : Port → Port → Type} {A B} (e : Sweep L A B)
    (p q : Port) (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    {leaf : ∀ {A B}, L A B → Prop} {leaf' : ∀ {A B}, J A B → Prop}
    (hp : ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖p v‖ ≤ 7*radius g k/2)
    (hq : ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖q v‖ ≤ 7*radius g k/2)
    (ht : e.Tagged g k leaf)
    (hl : ∀ {A B} (l : L A B), leaf l → (lift l).Tagged g (k+1) leaf') :
    (e.subst p q lift).Tagged g (k+1) leaf' := by
  induction e with
  | one l => exact hl l ht
  | three a r b l c ha hb hc =>
    obtain ⟨h₁,⟨h₂⟩,h₃,⟨h₄⟩,h₅⟩ := ht
    exact ⟨ha h₁,⟨pullTag h₂ q hq⟩,hb h₃,⟨pullTag h₄ p hp⟩,hc h₅⟩

abbrev taggedInner (g : Regime) (k : ℕ) {A B} (l : Inner A B) :=
  l.Tagged g k (fun _ => True)

private theorem tagged_pass (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1)
    {A B} (l : Inner A B) (h : taggedInner g k l) : taggedInner g (k+1) (innerPass g k j l) := by
  apply tagged_subst l _ _ _ (fun _ => label_small g k j _ hj (by norm_num))
    (fun _ => label_small g k j _ hj (by norm_num)) h
  rintro A B ⟨P⟩ _
  exact ⟨trivial,⟨freshTag g k .innerRight ..⟩,trivial,⟨freshTag g k .innerLeft ..⟩,trivial⟩

private theorem tagged_snake (g : Regime) (k : ℕ) {A B} (l : Inner A B) (h : taggedInner g k l)
    (m j : ℕ) (hj : j+2*m < 2*multiplicity g k+1) :
    (snakePass g k l m j).Tagged g (k+1) (taggedInner g (k+1)) := by
  induction m generalizing j with
  | zero => exact tagged_pass g k j (by omega) l h
  | succ m ih =>
    exact ⟨tagged_pass g k j (by omega) l h,⟨freshTag g k .outerRight ..⟩,
      tagged_pass g k (j+1) (by omega) l h,⟨freshTag g k .outerLeft ..⟩,ih _ (by omega)⟩

/-- Both finite stage constructions carry verified birth slabs on *all* fresh
and inherited turns, including offsets up to 7/2 times the current radius. -/
theorem stages_tagged (g : Regime) (k : ℕ) :
    (stages g k).itinerary.Tagged g k (taggedInner g k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    apply tagged_subst (stages g k).itinerary (label g k 0 (-10))
      (label g k (lastIndex (multiplicity g k) 0) 10) (fun l => snakePass g k l (multiplicity g k) 0)
      (fun _ => label_small _ _ _ _ (by omega) (by norm_num))
      (fun _ => label_small _ _ _ _ (by rw [lastIndex_eq]; omega) (by norm_num)) ih
    exact fun l hl => tagged_snake g k l hl (multiplicity g k) 0 (by omega)

private theorem radius_antitone (g : Regime) : Antitone (radius g) := by
  refine antitone_nat_of_succ_le fun k => ?_
  linarith [radius_contract g k, radius_pos g (k+1)]

private theorem plane_gap {g : Regime} {j k : ℕ} (hj : j ≤ k) {p q : TurnPlane}
    (hne : (p,j) ≠ (q,k)) :
    100*radius g j ≤ |p.atLevel j - q.atLevel k| := by
  have small := radius_antitone g (Nat.zero_le j)
  change radius g j ≤ 1/10000 at small
  have aj := planes_order j
  have ak := planes_order k
  have cj : 31/100 ≤ c j := by
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n:=j)
    simp only [c]; linarith
  have ck : 31/100 ≤ c k := by
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n:=k)
    simp only [c]; linarith
  by_cases hp : p=q
  · subst q
    have hl : j+1 ≤ k := by by_contra! h; apply hne; congr 1; omega
    have ma : StrictMono a := strictMono_nat_of_lt_succ fun n => (planes_order n).2.1
    have mc : StrictMono c := strictMono_nat_of_lt_succ fun n => (planes_order n).2.2.2.2.1
    have la := ma.monotone hl
    have lc := mc.monotone hl
    obtain ⟨ga,gc⟩ := plane_clearance g j
    cases p <;> simp only [TurnPlane.atLevel,b,d] <;> rw [le_abs] <;> first | left; linarith | right; linarith
  · have aj' : a j < 3/10 := lt_trans aj.2.1 aj.2.2.1
    have ak' : a k < 3/10 := lt_trans ak.2.1 ak.2.2.1
    have cj' : c j < 35/100 := lt_trans aj.2.2.2.2.1 aj.2.2.2.2.2.1
    have ck' : c k < 35/100 := lt_trans ak.2.2.2.2.1 ak.2.2.2.2.2.1
    cases p <;> cases q <;> simp only [TurnPlane.atLevel,b,d] <;> try contradiction
    all_goals rw [le_abs]; first | left; linarith | right; linarith

/-- Near points on any two tagged turns must come from exactly the same birth
level *and* turnaround plane. This comparison uses their actual parameter values. -/
theorem same_birth_of_close {g : Regime} {k : ℕ} {A B C D : Port} {e : Bend A B} {f : Bend C D}
    (E : BendTag g k e) (F : BendTag g k f)
    {v w : Space 2} (hv : ‖v‖ ≤ 7*radius g k/2) (hw : ‖w‖ ≤ 7*radius g k/2)
    {t u : I} (h : dist (xyz (e.run v t)) (xyz (f.run w u)) ≤ 5*radius g k) :
    (E.plane,E.level) = (F.plane,F.level) := by
  by_contra hn
  have ep := E.slab v hv t
  have fp := F.slab w hw u
  have hh := (PiLp.dist_apply_le (xyz (e.run v t)) (xyz (f.run w u)) 0).trans h
  change |(e.run v t).1-(f.run w u).1| ≤ _ at hh
  have ub : |E.plane.atLevel E.level - F.plane.atLevel F.level| ≤
      4*radius g E.level + 5*radius g k + 4*radius g F.level := by
    rw [abs_le] at *
    obtain ⟨em,ep'⟩ := ep
    obtain ⟨fm,fp'⟩ := fp
    obtain ⟨hm,hp⟩ := hh
    constructor <;> linarith
  rcases le_total E.level F.level with hl|hl
  · have := plane_gap (g:=g) hl hn
    linarith [radius_antitone g hl,radius_antitone g E.le_stage,radius_pos g E.level]
  · have hg := plane_gap (g:=g) hl (Ne.symm hn)
    rw [abs_sub_comm] at hg
    linarith [radius_antitone g hl,radius_antitone g F.le_stage,radius_pos g F.level]

/-- At every step a new birth bend and a parallel copy of *any* old bend
are too far apart to collide or allow a short chord. -/
theorem fresh_pull_slab_gap {g : Regime} {k : ℕ} {A B C D : Port}
    {e : Bend A B} {f : Bend C D} (E : BendTag g (k+1) e) (hE : E.level=k+1)
    (F : BendTag g k f) (p : Port)
    (hp : ∀ v, ‖v‖ ≤ 7*radius g (k+1)/2 → ‖p v‖ ≤ 7*radius g k/2)
    {v w : Space 2} (hv : ‖v‖ ≤ 7*radius g (k+1)/2) (hw : ‖w‖ ≤ 7*radius g (k+1)/2)
    (s t : I) : 5*radius g (k+1) < dist (xyz (e.run v s)) (xyz ((f.pull p).run w t)) := by
  by_contra! h
  have hh := same_birth_of_close E (pullTag F p hp) hv hw h
  have ht := Prod.mk.inj hh
  have hj : E.level=F.level := ht.2
  have := F.le_stage
  omega

end Shortcut.Tube
