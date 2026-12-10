/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Finite families of Lipschitz patches and the common circular-turn models -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.Chart
open Set Metric
open scoped unitInterval NNReal

abbrev Patch := Space 2 × I → (ℝ × Space 2)

def charts (R : ℝ) (C : ℝ≥0) (n : ℕ) (S : Space 2 → Set (ℝ × Space 2)) : Prop :=
  ∃ l : List Patch, l.length ≤ n ∧
    (∀ f ∈ l, LipschitzOnWith C f (closedBall 0 R ×ˢ univ)) ∧
    ∀ v, S v ⊆ ⋃ f ∈ l, range (fun t => f (v,t))

theorem charts_union {R C n m S T} (hs : charts R C n S) (ht : charts R C m T) :
    charts R C (n+m) (fun v => S v ∪ T v) := by
  obtain ⟨l,hl,h1,h2⟩ := hs
  obtain ⟨l',hl',h1',h2'⟩ := ht
  refine ⟨l++l',by simpa using Nat.add_le_add hl hl',?_,?_⟩
  · intro f hf
    exact (List.mem_append.mp hf).elim (h1 f) (h1' f)
  · intro v x hx
    rcases hx with hx | hx
    · obtain ⟨f,hf,ht⟩ := mem_iUnion₂.mp (h2 v hx)
      exact mem_iUnion₂.mpr ⟨f,List.mem_append_left _ hf,ht⟩
    · obtain ⟨f,hf,ht⟩ := mem_iUnion₂.mp (h2' v hx)
      exact mem_iUnion₂.mpr ⟨f,List.mem_append_right _ hf,ht⟩

theorem charts_mono {R C n m S T} (h : charts R C n S) (hn : n ≤ m) (hT : ∀ v, T v ⊆ S v) :
    charts R C m T := by
  obtain ⟨l,hl,h1,h2⟩ := h
  exact ⟨l,hl.trans hn,h1,fun v => (hT v).trans (h2 v)⟩

theorem charts_pull {R r C n S} (h : charts R C n S) {p : Space 2 → Space 2} (hp : LipschitzWith 1 p)
    (hm : MapsTo p (closedBall 0 r) (closedBall 0 R)) :
    charts r C n (fun v => S (p v)) := by
  obtain ⟨l,hl,h1,h2⟩ := h
  let G (z : Space 2 × I) := (p z.1,z.2)
  have hg : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [G,Prod.dist_eq] using max_le_max (show dist (p x.1) (p y.1) ≤ dist x.1 y.1 by
      simpa using hp.dist_le_mul x.1 y.1) (le_refl (dist x.2 y.2))
  refine ⟨l.map (fun f => f ∘ G),by simpa using hl,?_,?_⟩
  · intro f hf
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hf
    simpa using (h1 g hg').comp hg.lipschitzOnWith (fun z hz => ⟨hm hz.1,mem_univ _⟩)
  · intro v x hx
    obtain ⟨f,hf,t,ht⟩ := mem_iUnion₂.mp (h2 (p v) hx)
    exact mem_iUnion₂.mpr ⟨f ∘ G,List.mem_map.mpr ⟨f,hf,rfl⟩,t,ht⟩

/-- All shape parameters other than the rigid parent placement lie in a
single compact box. In particular the unit turn direction is a parameter,
so the bound is uniform even when the two attachment points approach. -/
abbrev Args := ℝ × ℝ × ℝ × Space 2 × Space 2 × Space 2 × Space 2 × Space 2 × ℝ

def model (i : Fin 3) (a : Args) : ℝ × Space 2 :=
  let x := a.1
  let side := a.2.1
  let rad := a.2.2.1
  let p := a.2.2.2.1
  let q := a.2.2.2.2.1
  let dir := a.2.2.2.2.2.1
  let u := a.2.2.2.2.2.2.1
  let v := a.2.2.2.2.2.2.2.1
  let t := a.2.2.2.2.2.2.2.2
  let r := rad - inner ℝ u dir
  let z := p+u
  let w := q+v
  match i.val with
  | 0 => (x+side*r*Real.sin (t*(Real.pi/2)), z+(r*(1-Real.cos (t*(Real.pi/2)))) • dir)
  | 1 => AffineMap.lineMap (x+side*r,z+r • dir) (x+side*r,w+r • (-dir)) t
  | _ => (x+side*r*Real.sin (t*(Real.pi/2)), w+(r*(1-Real.cos (t*(Real.pi/2)))) • (-dir))

attribute [local fun_prop] ContDiff.inner

theorem model_diff (i : Fin 3) : ContDiff ℝ 1 (model i) := by
  change ContDiff ℝ 1 (fun a : Args => model i a)
  fin_cases i <;> dsimp [model,AffineMap.lineMap_apply] <;> fun_prop

def modelBound (i : Fin 3) : ℝ≥0 :=
  Classical.choose ((model_diff i).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : Args) 10) (isCompact_closedBall ..))

def chartBound : ℝ≥0 := 30 + ∑ i : Fin 3, modelBound i

theorem model_lip (i : Fin 3) : LipschitzOnWith chartBound (model i) (closedBall 0 10) := by
  apply (Classical.choose_spec ((model_diff i).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : Args) 10) (isCompact_closedBall ..))).weaken
  exact (Finset.single_le_sum (f := modelBound) (fun _ _ => by positivity) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (by positivity))

def params (x side rad : ℝ) (p q dir : Space 2) (f g : Space 2 → Space 2) (z : Space 2 × I) : Args :=
  (x, side, rad, p, q, dir, f z.1, g z.1, z.2.val)

theorem params_lip (x side rad : ℝ) (p q dir : Space 2) (f g : Space 2 → Space 2)
    (hf : Isometry f) (hg : Isometry g) : LipschitzWith 1 (params x side rad p q dir f g) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp [params, Prod.dist_eq, hf.dist_eq, hg.dist_eq, Subtype.dist_eq]


/-- Sample every chart at zero transverse offset and at multiples of the child
radius along the unit parameter interval. -/
theorem charts_cover {X : Type*} [MetricSpace X] {R : ℝ} (hR : 0 < R) {C K : ℝ≥0}
    {n : ℕ} {S : Space 2 → Set (ℝ × Space 2)} (h : charts R C n S)
    (φ : (ℝ × Space 2) → X) (hφ : LipschitzWith K φ) :
    ∃ (N : ℕ) (c : Fin N → X), N ≤ n*(⌊1/R⌋₊+1) ∧
      ∀ v, ‖v‖ ≤ R → ∀ x ∈ S v, ∃ i, dist (φ x) (c i) ≤ (K:ℝ)*C*R := by
  classical
  obtain ⟨l,hl,hlip,hcov⟩ := h
  let m := ⌊1/R⌋₊ + 1
  have hj (j : Fin m) : (j:ℝ)*R ≤ 1 := by
    apply (le_div_iff₀ hR).mp
    exact (show (j.val:ℝ) ≤ (⌊1/R⌋₊:ℝ) by exact_mod_cast Nat.le_of_lt_succ j.isLt).trans
      (Nat.floor_le (by positivity))
  let sample (j : Fin m) : I := ⟨j*R,by positivity,hj j⟩
  let c (z : Fin l.length × Fin m) : X := φ (l[z.1.val] (0,sample z.2))
  refine ⟨l.length*m,c ∘ finProdFinEquiv.symm,Nat.mul_le_mul_right _ hl,?_⟩
  intro v hv x hx
  obtain ⟨f,hf,t,rfl⟩ := mem_iUnion₂.mp (hcov v hx)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hf
  let j : Fin m := ⟨⌊t.val/R⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right t.property.2 hR.le))⟩
  refine ⟨finProdFinEquiv (i,j),?_⟩
  have ht : j.val*R ≤ t.val := (le_div_iff₀ hR).mp (Nat.floor_le (div_nonneg t.property.1 hR.le))
  have hup := (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one (t.val/R))
  have hdist : dist (v,t) (0,sample j) ≤ R := by
    rw [Prod.dist_eq,dist_zero_right,max_le_iff]
    refine ⟨hv,?_⟩
    change |t.val - j.val*R| ≤ R
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    change t.val - (⌊t.val/R⌋₊:ℝ)*R ≤ R
    linarith
  have ha : (v,t) ∈ closedBall (0 : Space 2) R ×ˢ (univ : Set I) :=
    ⟨mem_closedBall_zero_iff.mpr hv,mem_univ _⟩
  have hb : (0,sample j) ∈ closedBall (0 : Space 2) R ×ˢ (univ : Set I) :=
    ⟨mem_closedBall_self hR.le,mem_univ _⟩
  have hsep := (hlip f hf).dist_le_mul _ ha _ hb
  have hw := hφ.dist_le_mul (f (v,t)) (f (0,sample j))
  change dist _ (c (finProdFinEquiv.symm (finProdFinEquiv (i,j)))) ≤ _
  rw [Equiv.symm_apply_apply]
  change dist _ (φ ((l.get i) (0,sample j))) ≤ _
  rw [hi]
  calc
    _ ≤ K * (C * R) := hw.trans (mul_le_mul_of_nonneg_left
      (hsep.trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg)) K.coe_nonneg)
    _ = _ := by ring

end Shortcut.Tube.Chart
