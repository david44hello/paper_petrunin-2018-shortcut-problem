/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing

/-! # Explicit two-level substitution of the rounded tube itinerary

A complete stage consists of an odd outer sweep of odd inner sweeps. The
induction constructs the entire path, with closed endpoint types at every
join and a transverse parameter for its parallel tracks.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

def axis (a b : Cell) : Fin 2 := if a.1 = b.1 then 1 else 0

/-- A half-turn flips the Bishop normal along the direction of its transverse step. -/
def trackSigns (w : ℕ) : ℕ → Signs
  | 0 => fun _ ↦ false
  | j+1 => flip (trackSigns w j) (axis (snake w j) (snake w (j+1)))

def point (g : Regime) (k j : ℕ) : ℝ → Space 2 :=
  gridPoint (width g k) (radius g (k+1)) (snake (width g k) j)

def label (g : Regime) (k j : ℕ) (off : ℝ) : Port :=
  slot (point g k j off) (trackSigns (width g k) j)

def tripling (g : Regime) (k j : ℕ) : {A B : Port} → Rod A B →
    Inner (A.comp (label g k j (-10))) (B.comp (label g k j 10))
  | _, _, .line P => by
    let f := trackSigns (width g k) j
    let m := slot (point g k j 0) (flip f 0)
    let rad := 4*radius g (k+1)
    exact .three (.one (.line _))
      (roundBend P (d (k+1)) 1 rad (point g k j (-10)) (point g k j 0) f (flip f 0))
      (.one (.line (P.comp m)))
      (roundBend P (c (k+1)) (-1) rad (point g k j 0) (point g k j 10) (flip f 0) f)
      (.one (.line _))

def innerPass (g : Regime) (k j : ℕ) {A B : Port} (l : Inner A B) :
    Inner (A.comp (label g k j (-10))) (B.comp (label g k j 10)) :=
  l.subst _ _ (tripling g k j)

theorem innerPass_count (g : Regime) (k j : ℕ) {A B : Port} (l : Inner A B) :
    (innerPass g k j l).count = l.count * 3 :=
  l.count_subst _ _ _ _ (fun t ↦ by cases t; rfl)

def lastIndex : ℕ → ℕ → ℕ
  | 0, j => j
  | m+1, j => lastIndex m (j+2)

theorem lastIndex_eq (m j : ℕ) : lastIndex m j = j+2*m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [lastIndex, ih]; omega

/-- Start at cell `j`, traverse `2*m+1` passes, and finish at cell `j+2*m`.
An interior backward parent block uses this same complete path reversed. -/
def snakePass (g : Regime) (k : ℕ) {A B : Port} (l : Inner A B) (m j : ℕ) :
    Outer (A.comp (label g k j (-10))) (B.comp (label g k (lastIndex m j) 10)) :=
  match m with
  | 0 => .one (innerPass g k j l)
  | m+1 => by
    let rad := 4*radius g (k+1)
    let f := trackSigns (width g k)
    exact .three (.one (innerPass g k j l))
      (roundBend B (b (k+1)) 1 rad (point g k j 10) (point g k (j+1) 10) (f j) (f (j+1)))
      (.one (innerPass g k (j+1) l))
      (roundBend A (a (k+1)) (-1) rad (point g k (j+1) (-10)) (point g k (j+2) (-10))
        (f (j+1)) (f (j+2)))
      (snakePass g k l m (j+2))

theorem snakePass_count (g : Regime) (k : ℕ) {A B : Port} (l : Inner A B) (m j : ℕ) :
    (snakePass g k l m j).count = 2*m+1 := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    change 1+1+(snakePass g k l m (j+2)).count = _
    rw [ih]; omega

/-- One stage, including the frames at the entry and exit caps. -/
structure Stage where
  entry : Port
  exitPort : Port
  itinerary : Outer entry exitPort

def Stage.advance (g : Regime) (k : ℕ) (S : Stage) : Stage where
  entry := S.entry.comp (label g k 0 (-10))
  exitPort := S.exitPort.comp (label g k (lastIndex (multiplicity g k) 0) 10)
  itinerary := S.itinerary.subst _ _ (fun l ↦ snakePass g k l (multiplicity g k) 0)

def basePort : Port := ⟨fun v ↦ !₂[(1/2:ℝ),1/2] + v, continuous_const.add continuous_id⟩

def stages (g : Regime) : ℕ → Stage
  | 0 => ⟨basePort, basePort, .one (.one (.line basePort))⟩
  | k+1 => (stages g k).advance g k

def stagePath (g : Regime) (k : ℕ) (v : Space 2) :=
  OuterPath (stages g k).itinerary v

/-- The radius-parameterized swept set, with the center path at offset zero. -/
def stageTube (g : Regime) (k : ℕ) : Set (Space 3) :=
  {z | ∃ v : Space 2, ‖v‖ ≤ radius g k ∧ z ∈ Set.range (stagePath g k v)}

theorem stageTube_nonempty (g : Regime) (k : ℕ) : (stageTube g k).Nonempty :=
  ⟨_, 0, by simpa using (radius_pos g k).le, 0, rfl⟩

theorem advance_count (g : Regime) (k : ℕ) (S : Stage) :
    (S.advance g k).itinerary.count = S.itinerary.count * (2*multiplicity g k+1) :=
  S.itinerary.count_subst _ _ _ _ fun l ↦ snakePass_count g k l _ _ 

theorem stages_count (g : Regime) (k : ℕ) :
    (stages g k).itinerary.count = ∏ j ∈ Finset.range k, (2*multiplicity g j+1) := by
  induction k with
  | zero => simp [stages, Sweep.count]
  | succ k ih => rw [stages, advance_count, ih, Finset.prod_range_succ]



open Set

/-- Universal tests on the leaves and all old turnaround stations. -/
def Sweep.Check {L : Port → Port → Type} (leg : ∀ {A B}, L A B → Prop) (low high : ℝ → Prop)
    {A B} : Sweep L A B → Prop
  | .one t => leg t
  | .three f r m l h => f.Check leg low high ∧ high r.station ∧
      m.Check leg low high ∧ low l.station ∧ h.Check leg low high

theorem Sweep.check_subst {L J : Port → Port → Type} {A B} (t : Sweep L A B)
    (p q : Port) (F : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    {leg : ∀ {A B}, L A B → Prop} {leg' : ∀ {A B}, J A B → Prop} {lo hi lo' hi' : ℝ → Prop}
    (ht : t.Check leg lo hi) (hl : ∀ x, lo x → lo' x) (hr : ∀ x, hi x → hi' x)
    (hF : ∀ {A B} (u : L A B), leg u → (F u).Check leg' lo' hi') :
    (t.subst p q F).Check leg' lo' hi' := by
  induction t with
  | one u => exact hF u ht
  | three a r b l c ha hb hc =>
    exact ⟨ha ht.1,hr _ ht.2.1,hb ht.2.2.1,hl _ ht.2.2.2.1,hc ht.2.2.2.2⟩

def innerSafe {A B} (g : Regime) (k : ℕ) (l : Inner A B) :=
  l.Check (fun _ ↦ True) (· ≤ c k+4*radius g k) (d k-4*radius g k ≤ ·)

def Stage.Safe (S : Stage) (g : Regime) (k : ℕ) :=
  S.itinerary.Check (innerSafe g k) (· ≤ a k+4*radius g k) (b k-4*radius g k ≤ ·)

private theorem margins (g : Regime) (k : ℕ) :
    a k+4*radius g k ≤ a (k+1)-9*radius g (k+1) ∧
    b (k+1)+9*radius g (k+1) ≤ b k-4*radius g k ∧
    c k+4*radius g k ≤ c (k+1)-9*radius g (k+1) ∧
    d (k+1)+9*radius g (k+1) ≤ d k-4*radius g k := by
  dsimp [b,d]
  obtain ⟨h,h'⟩ := plane_clearance g k
  have := radius_contract g k
  have := radius_pos g (k+1)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem innerSafe_pass {A B} (g : Regime) (k j : ℕ) (l : Inner A B) (hl : innerSafe g k l) :
    innerSafe g (k+1) (innerPass g k j l) := by
  obtain ⟨_,_,hc,hd⟩ := margins g k
  have := radius_pos g (k+1)
  apply l.check_subst _ _ _ hl (fun x hx ↦ by linarith)
    (fun x hx ↦ by linarith)
  intro A B t _
  cases t
  exact ⟨trivial,by simp [roundBend],trivial,by simp [roundBend],trivial⟩

private theorem snakePass_safe {A B} (g : Regime) (k m j : ℕ) (l : Inner A B) (hl : innerSafe g k l) :
    (snakePass g k l m j).Check (innerSafe g (k+1)) (· ≤ a (k+1)+4*radius g (k+1))
      (b (k+1)-4*radius g (k+1) ≤ ·) := by
  induction m generalizing j with
  | zero => exact innerSafe_pass g k j l hl
  | succ m ih => exact ⟨innerSafe_pass g k j l hl,by simp [roundBend],innerSafe_pass g k (j+1) l hl,
      by simp [roundBend],ih (j+2)⟩

theorem stages_safe (g : Regime) (k : ℕ) : (stages g k).Safe g k := by
  induction k with
  | zero => trivial
  | succ k ih =>
    obtain ⟨ha,hb,_,_⟩ := margins g k
    have := radius_pos g (k+1)
    apply Sweep.check_subst _ _ _ _ ih (fun x hx ↦ by linarith)
      (fun x hx ↦ by linarith)
    exact fun l hl ↦ snakePass_safe g k _ _ l hl

/-- Every inner block at depth `k` has exactly `3^k` horizontal crossings. -/
theorem inner_counts (g : Regime) (k : ℕ) :
    (stages g k).itinerary.Check (fun l ↦ l.count = 3^k) (fun _ ↦ True) (fun _ ↦ True) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Sweep.check_subst _ _ _ _ ih (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    intro A B l hl
    suffices ∀ m j, (snakePass g k l m j).Check (fun l ↦ l.count = 3^(k+1))
        (fun _ ↦ True) (fun _ ↦ True) from this _ _
    intro m j
    have hp (i) : (innerPass g k i l).count = 3^(k+1) := by rw [innerPass_count,hl,pow_succ]
    induction m generalizing j with
    | zero => exact hp j
    | succ m ih => exact ⟨hp j,trivial,hp _,trivial,ih _⟩



private abbrev thin (g : Regime) (k : ℕ) := 39/100 * radius g k

private theorem layout (g : Regime) (k : ℕ) :
    let s := radius g (k+1)
    0 ≤ a (k+1)-9*s ∧ a (k+1)+9*s ≤ c (k+1)-9*s ∧
    c (k+1)+9*s ≤ d (k+1)-9*s ∧ d (k+1)+9*s ≤ b (k+1)-9*s ∧ b (k+1)+9*s ≤ 1 := by
  dsimp only
  have h0 (i) : radius g i ≤ 1/10000 := by
    induction i with
    | zero => rfl
    | succ j ih => linarith [radius_contract g j, radius_pos g (j+1)]
  obtain ⟨_,ha,ha',hc,hc',hc'',hd,hd',hd'',hb,hb',_⟩ := planes_order k
  have hp : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : 1/5 ≤ a k := by dsimp [a]; linarith
  have hC : 31/100 ≤ c k := by dsimp [c]; linarith
  dsimp [b,d] at *
  have := h0 (k+1)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem small_slot (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k+1) {off : ℝ}
    (ho : |off| ≤ 10) (f : Signs) (v : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) :
    ‖slot (point g k j off) f v‖ ≤ thin g k := by
  apply (norm_add_le ..).trans
  rw [norm_signedVec]
  have := gridPoint_inside g k j hj ho
  dsimp only [point,thin]
  linarith [radius_contract g k, radius_pos g (k+1)]

private theorem turn_within (g : Regime) (k : ℕ) {P : Port} {x y plane side : ℝ}
    {p q : Space 2} (f g' : Signs) {S : Set Cylinder} (H : StraightIn P x y (thin g k) S)
    (hx : x ≤ plane-9*radius g (k+1)) (hy : plane+9*radius g (k+1) ≤ y)
    (hside : |side| ≤ 1) (hp : ‖p‖ < 36/100*radius g k) (hq : ‖q‖ < 36/100*radius g k) :
    (roundBend P plane side (4*radius g (k+1)) p q f g').Within (7/2*radius g (k+1)) S := by
  intro v hv z hz
  obtain ⟨w,he,hw,hz'⟩ := roundBend_region_wide P plane side _ _ p q f g' (radius_pos ..)
    (radius_contract ..) hside hp.le hq.le hv hz
  obtain ⟨hl,hr⟩ := abs_le.mp hz'
  simpa only [← he] using H w hw z.1 ⟨by linarith,by linarith⟩

private theorem straight_pull {A f : Port} {X Y x y R s : ℝ} {S : Set Cylinder}
    (H : StraightIn A X Y R S) (hx : X ≤ x) (hy : y ≤ Y) (hf : ∀ v, ‖v‖ ≤ s → ‖f v‖ ≤ R) :
    StraightIn (A.comp f) x y s S :=
  fun v hv t ht ↦ H (f v) (hf v hv) t ⟨hx.trans ht.1,ht.2.trans hy⟩

private theorem inner_within (g : Regime) (k j : ℕ) {A B} (l : Inner A B)
    (hl : innerSafe g k l) (hj : j < 2*multiplicity g k+1) {S : Set Cylinder} {X Y x y : ℝ}
    (H : l.Within Rod.run X Y (thin g k) S) (hx : X ≤ x) (hleft : x ≤ c (k+1)-9*radius g (k+1))
    (hright : d (k+1)+9*radius g (k+1) ≤ y) (hy : y ≤ Y) :
    (innerPass g k j l).Within Rod.run x y (7/2*radius g (k+1)) S := by
  have hs := radius_pos g (k+1)
  obtain ⟨_,_,hc,hd⟩ := margins g k
  obtain ⟨_,_,hcd,_,_⟩ := layout g k
  induction l generalizing X Y x y with
  | one rod =>
    cases rod
    have Hold := (within_rod (by linarith) |>.mp H)
    apply (within_three ..).mpr
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (within_rod (by change x ≤ d (k+1)-1*(4*radius g (k+1)); linarith)).mpr
      exact straight_pull Hold hx (by change d (k+1)-1*(4*radius g (k+1)) ≤ Y; linarith)
        (small_slot g k j hj (by norm_num) _)
    · exact turn_within g k _ _ Hold (by linarith) (by linarith) (by norm_num)
        (gridPoint_inside g k j hj (by norm_num)) (gridPoint_inside g k j hj (by norm_num))
    · apply (within_rod (by change c (k+1)-(-1)*(4*_) ≤ d (k+1)-1*(4*_); linarith)).mpr
      exact straight_pull Hold (by change X ≤ c (k+1)-(-1)*(4*_); linarith)
        (by change d (k+1)-1*(4*_) ≤ Y; linarith) (small_slot g k j hj (by norm_num) _)
    · exact turn_within g k _ _ Hold (by linarith) (by linarith) (by norm_num)
        (gridPoint_inside g k j hj (by norm_num)) (gridPoint_inside g k j hj (by norm_num))
    · apply (within_rod (by change c (k+1)-(-1)*(4*_) ≤ y; linarith)).mpr
      exact straight_pull Hold (by change X ≤ c (k+1)-(-1)*(4*_); linarith) hy
        (small_slot g k j hj (by norm_num) _)
  | three t r m b u ht hm hu =>
    obtain ⟨Ht,Hr,Hm,Hb,Hu⟩ := (within_three ..).mp H
    obtain ⟨hst,hsr,hsm,hsb,hsu⟩ := hl
    apply (within_three ..).mpr
    exact ⟨ht hst Ht hx hleft (hd.trans hsr) le_rfl,
      within_pull Hr _ (small_slot g k j hj (by norm_num) _),
      hm hsm Hm le_rfl (hsb.trans hc) (hd.trans hsr) le_rfl,
      within_pull Hb _ (small_slot g k j hj (by norm_num) _),
      hu hsu Hu le_rfl (hsb.trans hc) hright hy⟩

/-- The first and last legs are straight throughout the outer turnaround
windows, independently of how many inherited inner turns the block contains. -/
private theorem ends_within (g : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : innerSafe g k l)
    {X Y : ℝ} {S : Set Cylinder} (H : l.Within Rod.run X Y (thin g k) S)
    (hx : X ≤ c (k+1)-9*radius g (k+1)) (hy : d (k+1)+9*radius g (k+1) ≤ Y) :
    StraightIn A X (c (k+1)-9*radius g (k+1)) (thin g k) S ∧
    StraightIn B (d (k+1)+9*radius g (k+1)) Y (thin g k) S := by
  obtain ⟨_,_,hc,hd⟩ := margins g k
  obtain ⟨_,_,hcd,_,_⟩ := layout g k
  have := radius_pos g (k+1)
  induction l generalizing X Y with
  | one rod =>
    cases rod
    have hh := (within_rod (by linarith)).mp H
    exact ⟨fun v hv x h ↦ hh v hv x ⟨h.1,by linarith [h.2]⟩,
      fun v hv x h ↦ hh v hv x ⟨by linarith [h.1],h.2⟩⟩
  | three t r m b u ht _ hu =>
    obtain ⟨Ht,_,_,_,Hu⟩ := (within_three ..).mp H
    obtain ⟨hst,hsr,_,hsb,hsu⟩ := hl
    exact ⟨(ht hst Ht hx (hd.trans hsr)).1,(hu hsu Hu (hsb.trans hc) hy).2⟩



private abbrev drawInner : Draw Inner := fun l ↦ l.run Rod.run

private theorem snake_within (g : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : innerSafe g k l)
    {S : Set Cylinder} {X Y : ℝ} (H : l.Within Rod.run X Y (thin g k) S)
    (hX : X ≤ a (k+1)-9*radius g (k+1)) (hY : b (k+1)+9*radius g (k+1) ≤ Y)
    (m j : ℕ) (hj : j+2*m ≤ 2*multiplicity g k) {x y : ℝ} (hx : X ≤ x)
    (hlx : x ≤ c (k+1)-9*radius g (k+1)) (hry : d (k+1)+9*radius g (k+1) ≤ y) (hy : y ≤ Y) :
    (snakePass g k l m j).Within drawInner x y (7/2*radius g (k+1)) S := by
  have hs := radius_pos g (k+1)
  obtain ⟨_,hac,_,hdb,_⟩ := layout g k
  obtain ⟨hL,hR⟩ := ends_within g k l hl H (by linarith) (by linarith)
  induction m generalizing j x y with
  | zero => exact inner_within g k j l hl (by omega) H hx hlx hry hy
  | succ m ih =>
    let r := b (k+1)-1*(4*radius g (k+1))
    let a' := a (k+1)-(-1)*(4*radius g (k+1))
    have hr : d (k+1)+9*radius g (k+1) ≤ r := by dsimp [r]; linarith
    have hru : r ≤ Y := by dsimp [r]; linarith
    have ha : a' ≤ c (k+1)-9*radius g (k+1) := by dsimp [a']; linarith
    have hal : X ≤ a' := by dsimp [a']; linarith
    apply (within_three ..).mpr
    refine ⟨inner_within g k j l hl (by omega) H hx hlx hr hru, ?_,
      inner_within g k (j+1) l hl (by omega) H hal ha hr hru, ?_, ih (j+2) (by omega) hal ha hry hy⟩
    · exact turn_within g k _ _ hR hdb hY (by norm_num)
        (gridPoint_inside g k j (by omega) (by norm_num))
        (gridPoint_inside g k (j+1) (by omega) (by norm_num))
    · exact turn_within g k _ _ hL hX hac (by norm_num)
        (gridPoint_inside g k (j+1) (by omega) (by norm_num))
        (gridPoint_inside g k (j+2) (by omega) (by norm_num))

private theorem outer_within (g : Regime) (k : ℕ) {A B : Port} (t : Outer A B)
    (ht : t.Check (innerSafe g k) (· ≤ a k+4*radius g k) (b k-4*radius g k ≤ ·))
    {S : Set Cylinder} {x y : ℝ} (H : t.Within drawInner x y (thin g k) S)
    (hx : x ≤ a (k+1)-9*radius g (k+1)) (hy : b (k+1)+9*radius g (k+1) ≤ y) :
    (t.subst _ _ (fun l ↦ snakePass g k l (multiplicity g k) 0)).Within drawInner
      x y (7/2*radius g (k+1)) S := by
  obtain ⟨ha,hb,_,_⟩ := margins g k
  induction t generalizing x y with
  | one l =>
    obtain ⟨_,hac,_,hdb,_⟩ := layout g k
    have := radius_pos g (k+1)
    exact snake_within g k l ht H hx hy _ 0 (by omega) le_rfl (by linarith) (by linarith) le_rfl
  | three a r m l c h1 h2 h3 =>
    obtain ⟨H1,Hr,Hm,Hl,H3⟩ := (within_three ..).mp H
    obtain ⟨h1',hr',h2',hl',h3'⟩ := ht
    apply (within_three ..).mpr
    refine ⟨h1 h1' H1 hx (hb.trans hr'), ?_, h2 h2' Hm (hl'.trans ha) (hb.trans hr'), ?_,
      h3 h3' H3 (hl'.trans ha) hy⟩
    · apply within_pull Hr
      apply small_slot
      · rw [lastIndex_eq]; omega
      · norm_num
    · apply within_pull Hl
      apply small_slot
      · omega
      · norm_num

/-- Every full closed child disk, including both rounded old and new turns,
lies in the parent sweep at a transverse offset of norm at most `0.39 R`. -/
theorem stage_wide_nesting (g : Regime) (k : ℕ) (v : Space 2)
    (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (t : Set.Icc (0:ℝ) 1) :
    ∃ w : Space 2, ‖w‖ ≤ 39/100*radius g k ∧ stagePath g (k+1) v t ∈ Set.range (stagePath g k w) := by
  let S : Set Cylinder := {p | ∃ w : Space 2, ‖w‖ ≤ thin g k ∧
    p ∈ Set.range ((stages g k).itinerary.run drawInner 0 1 w)}
  have H : (stages g k).itinerary.Within drawInner 0 1 (thin g k) S :=
    fun w hw p hp ↦ ⟨w,hw,hp⟩
  obtain ⟨hx,_,_,_,hy⟩ := layout g k
  obtain ⟨w,hw,t',he⟩ := outer_within g k _ (stages_safe g k) H hx hy v hv ⟨t,rfl⟩
  exact ⟨w,hw,t',congrArg xyz he⟩

theorem stage_nesting (g : Regime) (k : ℕ) {z : Space 3} (hz : z ∈ stageTube g (k+1)) :
    ∃ w : Space 2, ‖w‖ ≤ 39/100*radius g k ∧ z ∈ Set.range (stagePath g k w) := by
  obtain ⟨v,hv,t,rfl⟩ := hz
  exact stage_wide_nesting g k v (by linarith [radius_pos g (k+1)]) t

theorem stageTube_nested (g : Regime) (k : ℕ) :
    stageTube g (k+1) ⊆ stageTube g k := by
  intro z hz
  obtain ⟨w,hw,hm⟩ := stage_nesting g k hz
  exact ⟨w,by linarith [radius_pos g k],hm⟩

end Shortcut.Tube
