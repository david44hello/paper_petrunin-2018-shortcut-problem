/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Grid
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! # Rounded turns and forward/backward/forward substitution

A port gives the transverse position of each parallel track on a horizontal leg.
A bend connects two ports at the *same* longitudinal station. Its actual
turnaround plateau is one corner radius farther out than this station.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

abbrev Port := C(Space 2, Space 2)
abbrev Cylinder := ℝ × Space 2

/-- Signs of the two transported transverse basis vectors on a horizontal leg. -/
abbrev Signs := Fin 2 → Bool

def flip (f : Signs) (i : Fin 2) : Signs := Function.update f i (!(f i))

def signedVec (f : Signs) (v : Space 2) : Space 2 :=
  !₂[if f 0 then -v 0 else v 0, if f 1 then -v 1 else v 1]

theorem continuous_signedVec (f : Signs) : Continuous (signedVec f) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> split <;> fun_prop

theorem norm_signedVec (f : Signs) (v : Space 2) : ‖signedVec f v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [signedVec]

def slot (p : Space 2) (f : Signs) : Port :=
  ⟨fun v ↦ p + signedVec f v, continuous_const.add (continuous_signedVec f)⟩

theorem slot_zero (p : Space 2) (f : Signs) : slot p f 0 = p := by
  simp [slot, signedVec]

/-- Parameterized parallel copies of a single U-turn. -/
structure Bend (a b : Port) where
  station : ℝ
  run (v : Space 2) : Path (station, a v) (station, b v)

def Bend.pull {a b : Port} (e : Bend a b) (f : Port) : Bend (a.comp f) (b.comp f) :=
  ⟨e.station, fun v ↦ e.run (f v)⟩

/-- Quarter-circle from a longitudinal leg to a transverse plateau, in parent
coordinates. Scalars `side` and `r` record the side and signed offset radius. -/
def quarter (x side r : ℝ) (p dir : Space 2) :
    Path (x,p) (x+side*r, p + r • dir) where
  toFun t := (x + side*r*Real.sin (t.val*(Real.pi/2)),
    p + (r*(1-Real.cos (t.val*(Real.pi/2)))) • dir)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The offset of a rounded turn uses the parallel-circle radius. Its plateau
joins the two arcs, and both ends use their specified transported labels. -/
def roundBend (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs) :
    Bend (P.comp (slot p f)) (P.comp (slot q g)) where
  station := plane-side*rad
  run v := by
    let x := plane-side*rad
    let dir := ‖q-p‖⁻¹ • (q-p)
    let r := rad - inner ℝ (signedVec f v) dir
    let z := slot p f v
    let w := slot q g v
    let enter := quarter x side r z dir
    let leave := quarter x side r w (-dir)
    let middle := Path.segment (x+side*r,z+r • dir) (x+side*r,w+r • (-dir))
    exact ((enter.trans middle).trans leave.symm).map
      (f := fun z : Cylinder ↦ (z.1, P z.2))
      (continuous_fst.prodMk (P.continuous.comp continuous_snd))

/-- An odd alternating sequence. The middle subchain is traversed in reverse. -/
inductive Sweep (Leaf : Port → Port → Type) : Port → Port → Type
  | one {A B} (leg : Leaf A B) : Sweep Leaf A B
  | three {A B C D E F} (first : Sweep Leaf A B) (right : Bend B C)
      (middle : Sweep Leaf D C) (left : Bend D E) (last : Sweep Leaf E F) : Sweep Leaf A F

def Sweep.count {leaf : Port → Port → Type} {a b : Port} : Sweep leaf a b → ℕ
  | .one _ => 1
  | .three f _ m _ l => f.count + m.count + l.count

/-- Substitute a full odd traversal at every leaf. The inherited right and
left turns keep their respective offsets throughout the old bend. -/
def Sweep.subst {L J : Port → Port → Type} (p q : Port)
    (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    {A B : Port} : Sweep L A B → Sweep J (A.comp p) (B.comp q)
  | .one t => lift t
  | .three a r b l c => .three (a.subst p q lift) (r.pull q)
      (b.subst p q lift) (l.pull p) (c.subst p q lift)

theorem Sweep.count_subst {L J : Port → Port → Type} (p q : Port) (N : ℕ)
    (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    (h : ∀ {A B} (l : L A B), (lift l).count = N)
    {A B} (t : Sweep L A B) : (t.subst p q lift).count = t.count * N := by
  induction t with
  | one l => simpa [subst,count] using h l
  | three _ _ _ _ _ ha hb hc => simp [subst,count,ha,hb,hc, Nat.add_mul]

/-- Run the alternating itinerary as an actual continuous path. Longitudinal
end coordinates may be cut inside the incoming and outgoing straight legs. -/
def Sweep.run {L : Port → Port → Type}
    (leg : ∀ {A B}, L A B → ∀ (x y : ℝ) (v : Space 2), Path (x,A v) (y,B v))
    {A B} : Sweep L A B → ∀ (x y : ℝ) (v : Space 2), Path (x,A v) (y,B v)
  | .one l, x, y, v => leg l x y v
  | .three a r b l c, x, y, v =>
    ((((a.run leg x r.station v).trans (r.run v)).trans
      (b.run leg l.station r.station v).symm).trans (l.run v)).trans (c.run leg l.station y v)

/-- An individual central crossing is horizontal, with one constant port. -/
inductive Rod : Port → Port → Type
  | line (A : Port) : Rod A A

abbrev Inner := Sweep Rod
abbrev Outer := Sweep Inner

def Rod.run : {A B : Port} → Rod A B → ∀ (x y : ℝ) (v : Space 2), Path (x,A v) (y,B v)
  | _, _, .line A, x, y, v => Path.segment (x,A v) (y,A v)

/-- World realization in Euclidean three-space. -/
def xyz (z : Cylinder) : Space 3 := !₂[z.1, z.2 0, z.2 1]

theorem continuous_xyz : Continuous xyz := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

def OuterPath {A B : Port} (stage : Outer A B) (v : Space 2) :
    Path (xyz (0, A v)) (xyz (1, B v)) :=
  (stage.run (fun l ↦ l.run Rod.run) 0 1 v).map continuous_xyz



open Set

/-- The parameter region containing the entire parallel turn, including the
plateau and both circular pieces. This estimate precedes realization by a port. -/
theorem roundBend_region_wide (P : Port) (plane side s R : ℝ) (p q : Space 2) (f g : Signs)
    (hs : 0 < s) (hcontract : 100000*s ≤ R) (hside : |side| ≤ 1)
    (hp : ‖p‖ ≤ 36/100*R) (hq : ‖q‖ ≤ 36/100*R) {v : Space 2} (hv : ‖v‖ ≤ 7/2*s)
    {z : Cylinder} (hz : z ∈ range ((roundBend P plane side (4*s) p q f g).run v)) :
    ∃ w : Space 2, z.2 = P w ∧ ‖w‖ ≤ 39/100*R ∧ |z.1-plane| ≤ 9*s := by
  let x := plane-side*(4*s)
  let dir := ‖q-p‖⁻¹ • (q-p)
  let r := 4*s - inner ℝ (signedVec f v) dir
  let u := slot p f v
  let w := slot q g v
  let enter := quarter x side r u dir
  let leave := quarter x side r w (-dir)
  let middle := Path.segment (x+side*r,u+r • dir) (x+side*r,w+r • (-dir))
  let T := Icc (plane-9*s) (plane+9*s) ×ˢ Metric.closedBall (0 : Space 2) (39/100*R)
  have hd : ‖dir‖ ≤ 1 := by
    by_cases he : q-p = 0
    · simp [dir,he]
    · simp [dir,norm_smul,he]
  have hi := (abs_real_inner_le_norm (signedVec f v) dir).trans
    (mul_le_of_le_one_right (norm_nonneg _) hd)
  rw [norm_signedVec] at hi
  have hrpos : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hi).2]
  have hr : |r| ≤ 15/2*s := by
    dsimp [r]; apply abs_le.mpr; constructor <;> linarith [(abs_le.mp hi).1,(abs_le.mp hi).2]
  have hbound (a : Space 2) (t : Signs) (ha : ‖a‖ ≤ 36/100*R) :
      ‖slot a t v‖ ≤ 36/100*R+7/2*s :=
    (norm_add_le ..).trans (add_le_add ha ((norm_signedVec t v).le.trans hv))
  have hpiece (U D : Space 2) (hU : ‖U‖ ≤ 36/100*R+7/2*s) (hD : ‖D‖ ≤ 1) :
      range (quarter x side r U D) ⊆ T := by
    rintro _ ⟨t,rfl⟩
    let θ := t.val*(Real.pi/2)
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg t.2.1 (by linarith [Real.pi_pos]))
      (by dsimp [θ]; nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) Real.pi_pos.le,Real.pi_pos])
    have hsr : 0 ≤ r*Real.sin θ := mul_nonneg hrpos hsin
    have hsu := mul_le_of_le_one_right hrpos (Real.sin_le_one θ)
    have hraw : |r*Real.sin θ-4*s| ≤ 4*s := abs_le.mpr
      ⟨by linarith,by linarith [(abs_le.mp hr).2]⟩
    have hab : |side*(r*Real.sin θ-4*s)| ≤ 4*s := by
      rw [abs_mul]; simpa using mul_le_mul hside hraw (abs_nonneg _) zero_le_one
    have hcos : |1-Real.cos θ| ≤ 2 := by
      exact abs_le.mpr ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ]⟩
    constructor
    · change x+side*r*Real.sin θ ∈ _
      constructor <;> dsimp [x] <;>
        linarith [(abs_le.mp hab).1,(abs_le.mp hab).2]
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖U + (r*(1-Real.cos θ)) • D‖ ≤ _
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
      have hb : |r| * |1-Real.cos θ| * ‖D‖ ≤ (15/2*s)*2*1 := by gcongr
      linarith
  have henter : range enter ⊆ T := hpiece u dir (hbound p f hp) hd
  have hleave : range leave ⊆ T := hpiece w (-dir) (hbound q g hq) (by simpa using hd)
  have hconv : Convex ℝ T := (convex_Icc ..).prod (convex_closedBall ..)
  have hm : range middle ⊆ T := by
    rw [Path.range_segment]
    exact hconv.segment_subset (henter enter.target_mem_range) (hleave leave.target_mem_range)
  obtain ⟨t,rfl⟩ := hz
  let z' := ((enter.trans middle).trans leave.symm) t
  have htotal : range ((enter.trans middle).trans leave.symm) ⊆ T := by
    simpa only [Path.trans_range,Path.symm_range,union_subset_iff] using And.intro ⟨henter,hm⟩ hleave
  have hz' : z' ∈ T := htotal ⟨t,rfl⟩
  refine ⟨z'.2, rfl, ?_, ?_⟩
  · simpa [Metric.mem_closedBall] using hz'.2
  · change |z'.1-plane| ≤ 9*s
    obtain ⟨hlo,hhi⟩ := hz'.1
    exact abs_le.mpr ⟨by linarith,by linarith⟩



theorem roundBend_region (P : Port) (plane side s R : ℝ) (p q : Space 2) (f g : Signs)
    (hs : 0 < s) (hcontract : 100000*s ≤ R) (hside : |side| ≤ 1)
    (hp : ‖p‖ ≤ 36/100*R) (hq : ‖q‖ ≤ 36/100*R) {v : Space 2} (hv : ‖v‖ ≤ s)
    {z : Cylinder} (hz : z ∈ range ((roundBend P plane side (4*s) p q f g).run v)) :
    ∃ w : Space 2, z.2 = P w ∧ ‖w‖ ≤ 39/100*R ∧ |z.1-plane| ≤ 9*s :=
  roundBend_region_wide P plane side s R p q f g hs hcontract hside hp hq (by linarith) hz

/-- A set contains all parallel tracks of a directed sweep for the specified
cuts and radius. The three-part characterization also works for reversed sweeps. -/
abbrev Draw (L : Port → Port → Type) :=
  ∀ {A B : Port}, L A B → ∀ (x y : ℝ) (v : Space 2), Path (x,A v) (y,B v)

def Sweep.Within {L : Port → Port → Type} {A B : Port} (t : Sweep L A B) (draw : Draw L)
    (x y R : ℝ) (S : Set Cylinder) : Prop :=
  ∀ v : Space 2, ‖v‖ ≤ R → range (t.run draw x y v) ⊆ S

def Bend.Within {A B : Port} (e : Bend A B) (R : ℝ) (S : Set Cylinder) : Prop :=
  ∀ v : Space 2, ‖v‖ ≤ R → range (e.run v) ⊆ S

theorem within_three {L : Port → Port → Type} (draw : Draw L) {A B C D E F : Port}
    (a : Sweep L A B) (r : Bend B C) (b : Sweep L D C) (l : Bend D E) (c : Sweep L E F)
    (x y R : ℝ) (S : Set Cylinder) :
    (a.three r b l c).Within draw x y R S ↔
      a.Within draw x r.station R S ∧ r.Within R S ∧ b.Within draw l.station r.station R S ∧
      l.Within R S ∧ c.Within draw l.station y R S := by
  simp only [Sweep.Within,Bend.Within,Sweep.run,Path.trans_range,Path.symm_range,union_subset_iff,
    forall_and, and_assoc]

theorem within_pull {A B : Port} {e : Bend A B} {R s : ℝ} {S : Set Cylinder} (he : e.Within R S)
    (p : Port) (hp : ∀ v, ‖v‖ ≤ s → ‖p v‖ ≤ R) : (e.pull p).Within s S :=
  fun v hv ↦ he (p v) (hp v hv)

def StraightIn (A : Port) (x y R : ℝ) (S : Set Cylinder) : Prop :=
  ∀ v : Space 2, ‖v‖ ≤ R → ∀ h ∈ Icc x y, (h,A v) ∈ S

private theorem line_range (v : Space 2) (x y : ℝ) (h : x ≤ y) :
    range (Path.segment (x,v) (y,v)) = Icc x y ×ˢ {v} := by
  ext z
  rw [Path.range_segment, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [AffineMap.lineMap_apply_module]
    change ((1-t)*x+t*y ∈ Icc x y) ∧ (1-t) • v + t • v ∈ ({v} : Set _)
    constructor
    · constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
    · rw [← add_smul,sub_add_cancel,one_smul]; rfl
  · rintro ⟨hz,hv⟩
    have hy : z.2 = v := hv
    obtain ⟨t,ht,he⟩ : z.1 ∈ AffineMap.lineMap x y '' Icc (0:ℝ) 1 := by
      rw [← segment_eq_image_lineMap, segment_eq_Icc h]; exact hz
    refine ⟨t,ht,Prod.ext he ?_⟩
    rw [AffineMap.lineMap_apply_module]
    change (1-t) • v + t • v = z.2
    rw [← add_smul,sub_add_cancel,one_smul,hy]

theorem within_rod {A : Port} {x y R : ℝ} {S : Set Cylinder} (h : x ≤ y) :
    (Sweep.one (Rod.line A)).Within Rod.run x y R S ↔ StraightIn A x y R S := by
  simp only [Sweep.Within,Sweep.run,Rod.run,line_range _ _ _ h]
  constructor
  · exact fun H v hv t ht ↦ H v hv ⟨ht,rfl⟩
  · intro H v hv z hz
    obtain ⟨hz,hy⟩ := hz
    simpa only [← (show z.2 = A v from hy)] using H v hv z.1 hz



open scoped unitInterval RealInnerProductSpace

private theorem xyz_dist_sq (p q : Cylinder) :
    dist (xyz p) (xyz q)^2 = (p.1-q.1)^2 + ‖p.2-q.2‖^2 := by
  simp [xyz, EuclideanSpace.dist_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, Real.dist_eq, PiLp.sub_apply]

theorem signedVec_sub (f : Signs) (v w : Space 2) :
    signedVec f (v-w) = signedVec f v - signedVec f w := by
  ext i; fin_cases i <;> simp [signedVec,PiLp.sub_apply] <;> split_ifs <;> ring

theorem signedVec_isometry (f : Signs) : Isometry (signedVec f) := by
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm,dist_eq_norm,← signedVec_sub,norm_signedVec]

theorem slot_isometry (p : Space 2) (f : Signs) : Isometry (slot p f) := by
  apply Isometry.of_dist_eq
  intro v w
  simpa [slot] using (signedVec_isometry f).dist_eq v w

/-- A parallel cross section is isometric for the Euclidean metric of the
ambient space, also at junctions and on the transverse plateaus. -/
def FiberIso {a b : Space 2 → Cylinder} (P : ∀ v, Path (a v) (b v)) : Prop :=
  ∀ t : I, Isometry fun v ↦ xyz (P v t)

theorem iso_trans {a b c : Space 2 → Cylinder}
    {P : ∀ v, Path (a v) (b v)} {Q : ∀ v, Path (b v) (c v)}
    (hP : FiberIso P) (hQ : FiberIso Q) :
    FiberIso (a := a) (b := c) (fun v ↦ (P v).trans (Q v)) := by
  intro t
  by_cases ht : (t : ℝ) ≤ 1/2
  · simp only [Path.trans_apply,dite_eq_left ht]
    exact hP _
  · simp only [Path.trans_apply,dite_eq_right ht]
    exact hQ _

theorem rod_iso {A B : Port} (l : Rod A B) (hA : Isometry A) (x y : ℝ) :
    FiberIso (fun v ↦ l.run x y v) := by
  cases l
  intro t
  apply Isometry.of_dist_eq
  intro v w
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [xyz_dist_sq]
  simp only [Rod.run,Path.segment_apply,AffineMap.lineMap_apply_module,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,← add_smul,sub_add_cancel,one_smul,sub_self,
    ← dist_eq_norm,hA.dist_eq]
  norm_num

theorem pull_iso {A B : Port} (e : Bend A B) (H : FiberIso e.run) (p : Port) (hp : Isometry p) :
    FiberIso (e.pull p).run := fun t ↦ (H t).comp hp

private def arcShift (side sn cs : ℝ) (dir w : Space 2) : Cylinder :=
  (-side * ⟪w,dir⟫ * sn, w - (⟪w,dir⟫*(1-cs)) • dir)

private theorem arcShift_size (side sn cs : ℝ) (dir w : Space 2)
    (hs : side^2 = 1) (ha : sn^2+cs^2 = 1) (hd : ‖dir‖ = 1) :
    (arcShift side sn cs dir w).1^2 + ‖(arcShift side sn cs dir w).2‖^2 = ‖w‖^2 := by
  simp only [arcShift,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hd,mul_one,
    mul_pow,neg_sq,sq_abs,hs,one_mul]
  linear_combination ⟪w,dir⟫^2 * ha

private def quarterPoint (x side r : ℝ) (p dir : Space 2) (t : I) : Cylinder :=
  (x + side*r*Real.sin (t.val*(Real.pi/2)),p+(r*(1-Real.cos (t.val*(Real.pi/2)))) • dir)

private theorem quarter_apply (x side r : ℝ) (p dir : Space 2) (t : I) :
    quarter x side r p dir t = quarterPoint x side r p dir t := rfl

private theorem quarter_diff (x side r : ℝ) (p dir v w : Space 2) (t : I) :
    quarter x side (r-⟪v,dir⟫) (p+v) dir t -
    quarter x side (r-⟪w,dir⟫) (p+w) dir t =
      arcShift side (Real.sin (t.val*(Real.pi/2))) (Real.cos (t.val*(Real.pi/2))) dir (v-w) := by
  apply Prod.ext
  · dsimp [quarter,arcShift]
    rw [inner_sub_left]; ring
  · dsimp [quarter,arcShift]
    rw [inner_sub_left]; module

private theorem turn_quarter_dist (P : Port) (hP : Isometry P) (side : ℝ) (hs : side^2 = 1)
    (p q : Cylinder) (sn cs : ℝ) (dir w : Space 2) (ha : sn^2+cs^2 = 1) (hd : ‖dir‖ = 1)
    (he : p-q = arcShift side sn cs dir w) :
    dist (xyz (p.1,P p.2)) (xyz (q.1,P q.2)) = ‖w‖ := by
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [xyz_dist_sq,← dist_eq_norm,hP.dist_eq,dist_eq_norm]
  change (p-q).1^2 + ‖(p-q).2‖^2 = _
  rw [he]
  exact arcShift_size _ _ _ _ _ hs ha hd

/-- Reflection of an incoming transverse displacement through the mid-plane
of the turn gives its outgoing displacement. -/
def Reflects (f g : Signs) (dir : Space 2) : Prop :=
  ∀ v, signedVec g v = signedVec f v - (2*⟪signedVec f v,dir⟫) • dir

theorem roundBend_iso (P : Port) (hP : Isometry P) (plane side rad : ℝ) (p q : Space 2)
    (f g : Signs) (hs : side^2 = 1) (hd : ‖‖q-p‖⁻¹ • (q-p)‖ = 1)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) : FiberIso (roundBend P plane side rad p q f g).run := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let R (v : Space 2) := rad-⟪signedVec f v,e⟫
  let U (v : Space 2) := quarter x side (R v) (slot p f v) e
  let V (v : Space 2) := quarter x side (R v) (slot q g v) (-e)
  let L (v : Space 2) := Path.segment (x+side*R v,slot p f v+R v • e)
      (x+side*R v,slot q g v+R v • (-e))
  have he : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hd,one_pow]
  have href' (v) : ⟪signedVec g v,-e⟫ = ⟪signedVec f v,e⟫ := by
    rw [href,inner_neg_right,inner_sub_left,real_inner_smul_left,he]; ring
  have hu (v w : Space 2) (t : I) := quarter_diff x side rad p e (signedVec f v) (signedVec f w) t
  have hv (v w : Space 2) (t : I) : V v t - V w t = arcShift side
      (Real.sin (t.val*(Real.pi/2))) (Real.cos (t.val*(Real.pi/2))) (-e) (signedVec g (v-w)) := by
    change quarterPoint x side (rad-⟪signedVec f v,e⟫) (q+signedVec g v) (-e) t -
      quarterPoint x side (rad-⟪signedVec f w,e⟫) (q+signedVec g w) (-e) t = _
    rw [← href' v, ← href' w, signedVec_sub]
    exact quarter_diff x side rad q (-e) (signedVec g v) (signedVec g w) t
  have hl (v w : Space 2) (t : I) : L v t - L w t = arcShift side 1 0 e (signedVec f (v-w)) := by
    have h1 := href v
    have h2 := href w
    change signedVec g v = signedVec f v - (2*⟪signedVec f v,e⟫) • e at h1
    change signedVec g w = signedVec f w - (2*⟪signedVec f w,e⟫) • e at h2
    change (AffineMap.lineMap _ _) (t : ℝ) - (AffineMap.lineMap _ _) (t : ℝ) = _
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,signedVec_sub,arcShift,inner_sub_left]
    apply Prod.ext
    · dsimp [R]; ring
    · dsimp [R,slot]; rw [h1,h2]; module
  intro t
  apply Isometry.of_dist_eq
  intro v w
  let lift (z : Cylinder) : Space 3 := xyz (z.1,P z.2)
  change dist (lift ((((U v).trans (L v)).trans (V v).symm) t))
      (lift ((((U w).trans (L w)).trans (V w).symm) t)) = _
  simp only [Path.trans_apply,Path.symm_apply]
  split
  · split
    · exact (turn_quarter_dist P hP side hs _ _ _ _ e _ (Real.sin_sq_add_cos_sq _) hd (hu v w _)).trans
        (by rw [← dist_eq_norm,(signedVec_isometry f).dist_eq])
    · exact (turn_quarter_dist P hP side hs _ _ _ _ e _ (by norm_num) hd (hl v w _)).trans
        ((norm_signedVec f _).trans (dist_eq_norm ..).symm)
  · exact (turn_quarter_dist P hP side hs _ _ _ _ (-e) _ (Real.sin_sq_add_cos_sq _)
      (by simpa using hd) (hv v w _)).trans ((norm_signedVec g _).trans (dist_eq_norm ..).symm)

end Shortcut.Tube
