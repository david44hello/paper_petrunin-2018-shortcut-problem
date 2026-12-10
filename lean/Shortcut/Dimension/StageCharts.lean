/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.TurnPatches
public import Shortcut.Tube.Construction

/-! # Counting bounded Lipschitz patches in the explicit iterated routing -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.Chart
open Set Metric
open scoped NNReal unitInterval

private def GoodBend {A B : Port} (R : ℝ) (e : Bend A B) : Prop :=
  |e.station| ≤ 10 ∧ charts R chartBound 3 (fun v => range (e.run v))

private def Good {L : Port → Port → Type} (R : ℝ) (P : ∀ {A B}, L A B → Prop) :
    ∀ {A B}, Sweep L A B → Prop
  | A,B,.one l => LipschitzWith 1 A ∧ LipschitzWith 1 B ∧ P l
  | _,_,.three f r m l h => Good R P f ∧ GoodBend R r ∧ Good R P m ∧ GoodBend R l ∧ Good R P h

private theorem ends {L : Port → Port → Type} {R} {P : ∀ {A B}, L A B → Prop}
    {A B} (s : Sweep L A B) (hs : Good R P s) : LipschitzWith 1 A ∧ LipschitzWith 1 B := by
  induction s with
  | one l => exact ⟨hs.1,hs.2.1⟩
  | three _ _ _ _ _ h _ h' => exact ⟨(h hs.1).1,(h' hs.2.2.2.2).2⟩

private theorem good_subst {L J : Port → Port → Type} {R r : ℝ}
    {P : ∀ {A B}, L A B → Prop} {Q : ∀ {A B}, J A B → Prop}
    (p q : Port) (hp : LipschitzWith 1 p) (hq : LipschitzWith 1 q)
    (mp : MapsTo p (closedBall 0 r) (closedBall 0 R)) (mq : MapsTo q (closedBall 0 r) (closedBall 0 R))
    (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    (hlift : ∀ {A B} (l : L A B), LipschitzWith 1 A → LipschitzWith 1 B → P l → Good r Q (lift l))
    {A B} (s : Sweep L A B) (hs : Good R P s) : Good r Q (s.subst p q lift) := by
  induction s with
  | one l => exact hlift l hs.1 hs.2.1 hs.2.2
  | three _ _ _ _ _ i1 i2 i3 =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs
    exact ⟨i1 h1,⟨h2.1,charts_pull h2.2 hq mq⟩,i2 h3,⟨h4.1,charts_pull h4.2 hp mp⟩,i3 h5⟩

private abbrev GI {A B} (R : ℝ) (l : Inner A B) := Good R (fun _ => True) l
private abbrev GO {A B} (R : ℝ) (l : Outer A B) := Good R (GI R) l

private theorem thin (g : Regime) (k : ℕ) : radius g k ≤ 1/10000 := by
  induction k with
  | zero => rfl
  | succ k ih => linarith [radius_contract g k,radius_pos g (k+1)]

private theorem label_lip (g : Regime) (k j) (off) : LipschitzWith 1 (label g k j off) :=
  (slot_isometry _ _).lipschitzWith 

private theorem label_maps (g : Regime) (k j) (hj : j < 2*multiplicity g k+1)
    {off : ℝ} (hoff : |off| ≤ 10) :
    MapsTo (label g k j off) (closedBall 0 (radius g (k+1))) (closedBall 0 (radius g k)) := by
  intro v hv
  have h := norm_add_le (point g k j off) (signedVec (trackSigns (width g k) j) v)
  rw [norm_signedVec] at h
  rw [mem_closedBall_zero_iff] at hv ⊢
  change ‖point g k j off + signedVec _ v‖ ≤ _
  have hpt := gridPoint_inside g k j hj hoff
  change ‖point g k j off‖ < _ at hpt
  linarith [radius_contract g k,radius_pos g (k+1)]

private theorem fresh {A : Port} (hA : LipschitzWith 1 A) (g : Regime) (k : ℕ)
    {plane side : ℝ} (hx : |plane| ≤ 1) (hside : |side| ≤ 1)
    {j j' : ℕ} (hj : j < 2*multiplicity g k+1) (hj' : j' < 2*multiplicity g k+1)
    {t t' : ℝ} (ht : |t| ≤ 10) (ht' : |t'| ≤ 10) (f f' : Signs) :
    GoodBend (radius g (k+1)) (roundBend A plane side (4*radius g (k+1))
      (point g k j t) (point g k j' t') f f') := by
  have hs := radius_pos g (k+1)
  have hR := thin g (k+1)
  constructor
  · change |plane - side*(4*radius g (k+1))| ≤ 10
    calc
      _ ≤ |plane| + |side| * (4*radius g (k+1)) := by
        simpa [abs_mul, abs_of_nonneg hs.le] using abs_sub plane (side*(4*radius g (k+1)))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hside hs.le]
  · apply round_charts A hA _ _ _ _ _ _ _ hs.le (by linarith) hx hside
    · have h := gridPoint_inside g k j hj ht
      change ‖point g k j t‖ < _ at h
      linarith [thin g k]
    · have h := gridPoint_inside g k j' hj' ht'
      change ‖point g k j' t'‖ < _ at h
      linarith [thin g k]

private theorem plane_bounds (k : ℕ) : |a k| ≤ 1 ∧ |b k| ≤ 1 ∧ |c k| ≤ 1 ∧ |d k| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := planes_order k
  simp only [abs_le]
  repeat' constructor
  all_goals linarith

private theorem lip_comp {A B : Port} (hA : LipschitzWith 1 A) (hB : LipschitzWith 1 B) :
    LipschitzWith 1 (A.comp B) := by simpa using hA.comp hB

private theorem inner_good (g : Regime) (k j : ℕ) {A B} (l : Inner A B)
    (hj : j < 2*multiplicity g k+1) (hl : GI (radius g k) l) :
    GI (radius g (k+1)) (innerPass g k j l) := by
  apply good_subst _ _ (label_lip _ _ _ _) (label_lip _ _ _ _) (label_maps g k j hj (by norm_num))
    (label_maps g k j hj (by norm_num)) _ _ _ hl
  intro A B rod hA hB _
  cases rod
  have h1 := lip_comp hA (label_lip g k j (-10))
  have h3 := lip_comp hA (label_lip g k j 10)
  have h2 := lip_comp hA ((slot_isometry (point g k j 0) (flip (trackSigns (width g k) j) 0)).lipschitzWith)
  obtain ⟨_,_,hc,hd⟩ := plane_bounds (k+1)
  exact ⟨⟨h1,h1,trivial⟩,fresh hA g k hd (by norm_num) hj hj (by norm_num) (by norm_num) _ _,
    ⟨h2,h2,trivial⟩, fresh hA g k hc (by norm_num) hj hj (by norm_num) (by norm_num) _ _,
    ⟨h3,h3,trivial⟩⟩

private theorem outer_one {R A B} {l : Inner A B} (h : GI R l) : GO R (.one l) :=
  ⟨(ends l h).1,(ends l h).2,h⟩

private theorem snake_good (g : Regime) (k : ℕ) {A B} (l : Inner A B)
    (hl : GI (radius g k) l) (m j : ℕ) (hj : j+2*m < 2*multiplicity g k+1) :
    GO (radius g (k+1)) (snakePass g k l m j) := by
  induction m generalizing j with
  | zero => exact outer_one (inner_good g k j l (by omega) hl)
  | succ m ih =>
    obtain ⟨ha,hb,_,_⟩ := plane_bounds (k+1)
    obtain ⟨hA,hB⟩ := ends l hl
    exact ⟨outer_one (inner_good g k j l (by omega) hl),
      fresh hB g k hb (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) _ _,
      outer_one (inner_good g k (j+1) l (by omega) hl),
      fresh hA g k ha (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) _ _,
      ih _ (by omega)⟩

private theorem stages_good (g : Regime) (k : ℕ) : GO (radius g k) (stages g k).itinerary := by
  induction k with
  | zero =>
    have h : LipschitzWith 1 basePort := by
      apply LipschitzWith.of_dist_le_mul
      simp [basePort]
    exact ⟨h,h,h,h,trivial⟩
  | succ k ih =>
    exact good_subst _ _ (label_lip _ _ _ _) (label_lip _ _ _ _) (label_maps g k 0 (by omega) (by norm_num))
      (label_maps g k _ (by rw [lastIndex_eq]; omega) (by norm_num)) _
      (fun l _ _ h => snake_good g k l h _ 0 (by omega)) _ ih

private theorem rod_charts {A B} (r : Rod A B) (hA : LipschitzWith 1 A) (R x y : ℝ)
    (hx : |x| ≤ 10) (hy : |y| ≤ 10) : charts R chartBound 1 (fun v => range (r.run x y v)) := by
  cases r
  let f : Patch := fun z => (x+(z.2:ℝ)*(y-x), A z.1)
  have he (v : Space 2) (t : I) : (Rod.run (Rod.line A) x y v) t = f (v,t) := by
    rw [Rod.run,Path.segment_apply,AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1-(t:ℝ))*x+(t:ℝ)*y = x+(t:ℝ)*(y-x)
      ring
    · change (1-(t:ℝ)) • A v+(t:ℝ) • A v = A v
      rw [← add_smul,sub_add_cancel,one_smul]
  have hxy : |y-x| ≤ 20 := (abs_sub y x).trans (by linarith)
  have h30 : (30:ℝ≥0) ≤ chartBound := le_add_of_nonneg_right (by positivity)
  refine ⟨[f],by simp,?_,?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst g
    apply LipschitzOnWith.weaken _ h30
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [f,Prod.dist_eq, NNReal.coe_ofNat, max_le_iff]
    constructor
    · rw [Real.dist_eq, show x+↑z.2*(y-x)-(x+↑w.2*(y-x)) =
        ((z.2:ℝ)-w.2)*(y-x) by ring,abs_mul]
      have ht : |(z.2:ℝ)-w.2| ≤ max (dist z.1 w.1) (dist z.2 w.2) :=
        le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hxy (abs_nonneg ((z.2:ℝ)-w.2)),
        abs_nonneg ((z.2:ℝ)-w.2)]
    · have h1 := hA.dist_le_mul z.1 w.1
      simp only [NNReal.coe_one,one_mul] at h1
      linarith [le_max_left (dist z.1 w.1) (dist z.2 w.2),dist_nonneg (x:=z.1) (y:=w.1)]
  · intro v z hz
    obtain ⟨t,rfl⟩ := hz
    exact mem_iUnion₂.mpr ⟨f,by simp,t,(he v t).symm⟩

private theorem draw_charts {L : Port → Port → Type} (P Q : ∀ {A B}, L A B → Prop)
    (leg : ∀ {A B}, L A B → ∀ x y : ℝ, ∀ v : Space 2, Path (x,A v) (y,B v))
    (R : ℝ) (cost : ℕ)
    (bound : ∀ {A B} (l : L A B), LipschitzWith 1 A → LipschitzWith 1 B → P l → Q l →
      ∀ x y : ℝ, |x| ≤ 10 → |y| ≤ 10 → ∃ n, n+3 ≤ cost ∧
        charts R chartBound n (fun v => range (leg l x y v)))
    {A B} (s : Sweep L A B) (hs : Good R P s) (hQ : s.Check Q (fun _ => True) (fun _ => True))
    (x y : ℝ) (hx : |x| ≤ 10) (hy : |y| ≤ 10) :
    ∃ n, n+3 ≤ cost*s.count ∧ charts R chartBound n (fun v => range (s.run leg x y v)) := by
  induction s generalizing x y with
  | one l => simpa [Sweep.count,Sweep.run] using bound l hs.1 hs.2.1 hs.2.2 hQ x y hx hy
  | three a r b l c i1 i2 i3 =>
    obtain ⟨ha,hr,hb,hl,hc⟩ := hs
    obtain ⟨na,hna,hca⟩ := i1 ha hQ.1 x r.station hx hr.1
    obtain ⟨nb,hnb,hcb⟩ := i2 hb hQ.2.2.1 l.station r.station hl.1 hr.1
    obtain ⟨nc,hnc,hcc⟩ := i3 hc hQ.2.2.2.2 l.station y hl.1 hy
    refine ⟨na+3+nb+3+nc,?_,?_⟩
    · simp only [Sweep.count,Nat.mul_add]
      omega
    · simpa only [Sweep.run,Path.trans_range,Path.symm_range] using
        charts_union (charts_union (charts_union (charts_union hca hr.2) hcb) hl.2) hcc

private theorem all_true {L : Port → Port → Type} {A B} (s : Sweep L A B) :
    s.Check (fun _ => True) (fun _ => True) (fun _ => True) := by
  induction s with
  | one => trivial
  | three _ _ _ _ _ h1 h2 h3 => exact ⟨h1,trivial,h2,trivial,h3⟩

/-- At depth k there are at most four uniformly Lipschitz charts per horizontal
rod. Both the number of rods and the number of turns come from the actual syntax. -/
theorem stages_charts (g : Regime) (k : ℕ) :
    charts (radius g k) chartBound (4 * 3^k * (stages g k).itinerary.count)
      (fun v => range ((stages g k).itinerary.run (fun l => l.run Rod.run) 0 1 v)) := by
  obtain ⟨n,hn,h⟩ := draw_charts (GI (radius g k)) (fun l => l.count = 3^k)
    (fun l => l.run Rod.run) _ (4*3^k) (fun l _ _ hl he x y hx hy => by
      obtain ⟨n,hn,h⟩ := draw_charts (fun _ => True) (fun _ => True) Rod.run _ 4
        (fun r hA _ _ _ x y hx hy => ⟨1,le_rfl,rod_charts r hA _ x y hx hy⟩) l hl
        (all_true l) x y hx hy
      exact ⟨n,he ▸ hn,h⟩) _ (stages_good g k) (inner_counts g k) 0 1 (by norm_num) (by norm_num)
  exact charts_mono h (by omega) (fun _ => Subset.rfl)

end Shortcut.Tube.Chart
