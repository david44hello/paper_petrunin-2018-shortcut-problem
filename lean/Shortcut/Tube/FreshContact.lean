/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.InheritedContact
public import Shortcut.Tube.MixedTurnOrigins
import all Shortcut.Tube.BendOrigins
import all Shortcut.Tube.MixedVisits

/-! # Classification of collisions between newly created grid connectors -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

def TurnPlane.outer : TurnPlane → Bool
  | .outerLeft | .outerRight => true
  | _ => false

def TurnPlane.firstOff : TurnPlane → ℝ
  | .outerLeft | .innerRight => -10
  | .innerLeft => 0
  | .outerRight => 10

def TurnPlane.lastOff : TurnPlane → ℝ
  | .outerRight | .innerLeft => 10
  | .outerLeft => -10
  | .innerRight => 0

def TurnPlane.stride (p : TurnPlane) : ℕ := if p.outer then 1 else 0

/-- One explicit connector at its birth step. The old rod is a witnessed
occurrence, and the parity records the disjoint outer domino pairing. -/
@[ext] structure FreshSite (g : Regime) (k : ℕ) where
  port : Port
  member : port ∈ windowPorts g k
  plane : TurnPlane
  cell : ℕ
  index_bound : cell + plane.stride ≤ 2*multiplicity g k
  parity : (plane = .outerLeft → cell%2 = 1) ∧ (plane = .outerRight → cell%2 = 0)

namespace FreshSite
variable {g : Regime} {k : ℕ} (S : FreshSite g k)

def p := point g k S.cell S.plane.firstOff
def q := point g k (S.cell+S.plane.stride) S.plane.lastOff
def f := match S.plane with
  | .innerLeft => flip (trackSigns (width g k) S.cell) 0
  | _ => trackSigns (width g k) S.cell
def h := match S.plane with
  | .innerRight => flip (trackSigns (width g k) S.cell) 0
  | .innerLeft => trackSigns (width g k) S.cell
  | _ => trackSigns (width g k) (S.cell+1)
def bend := roundBend S.port (S.plane.atLevel (k+1)) S.plane.side (4*radius g (k+1)) S.p S.q S.f S.h

theorem parent_iso : Isometry S.port := by
  obtain ⟨a,ha⟩ := (mem_windowPorts_iff g k _).mp S.member
  rw [← ha]; exact addressPort_isometry g k a 

private lemma layout : ‖S.p‖ ≤ 36/100*radius g k ∧ ‖S.q‖ ≤ 36/100*radius g k := by
  have e := S.index_bound
  exact ⟨(gridPoint_inside g k _ (by omega) (by cases S.plane <;> norm_num [TurnPlane.firstOff])).le,
    (gridPoint_inside g k _ (by omega) (by cases S.plane <;> norm_num [TurnPlane.lastOff])).le⟩

def tag : BendTag g (k+1) S.bend where
  level := k+1
  plane := S.plane
  pos := Nat.zero_lt_succ _
  le_stage := le_rfl
  station := rfl
  slab _ hv := roundBend_wide_slab S.port _ _ _ (radius_pos g (k+1)) (by cases S.plane <;> norm_num [TurnPlane.side])
    S.p S.q S.f S.h _ hv

private lemma parent_distance (v : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (t : I) :
    dist (S.bend.run v t).2 (S.port 0) ≤ 39/100*radius g k := by
  obtain ⟨b,he,hb,_⟩ := roundBend_region_wide S.port _ _ _ _ S.p S.q S.f S.h (radius_pos ..)
    (radius_contract g k) (by cases S.plane <;> norm_num [TurnPlane.side] : |S.plane.side| ≤ 1)
    S.layout.1 S.layout.2 hv (mem_range_self t)
  change (S.bend.run v t).2 = S.port b at he
  rwa [he,S.parent_iso.dist_eq,dist_zero_right]

private lemma parent_eq_of_collision (T : FreshSite g k) (v w : Space 2) (s t : I)
    (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    (eq : S.bend.run v s = T.bend.run w t) : S.port=T.port := by
  obtain ⟨a,ha⟩ := (mem_windowPorts_iff g k _).mp S.member
  obtain ⟨b,hb⟩ := (mem_windowPorts_iff g k _).mp T.member
  by_contra hn
  have hne : a ≠ b := fun h => hn (ha.symm.trans ((congrArg (addressPort g k) h).trans hb))
  have gap := address_center_gap g k hne
  rw [ha,hb] at gap
  have x := S.parent_distance v hv s
  have y := T.parent_distance w hw t
  rw [eq] at x
  linarith [dist_triangle_left (S.port 0) (T.port 0) (T.bend.run w t).2, radius_pos g k,
    dist_comm (T.bend.run w t).2 (S.port 0),dist_comm (T.bend.run w t).2 (T.port 0)]

private lemma inner_center (hpl : S.plane.outer=false) (t : I) :
    dist (S.bend.run 0 t).2 (S.port (point g k S.cell 0)) ≤ 10*radius g (k+1) := by
  have hlength : ‖S.q-S.p‖ = 10*radius g (k+1) := by
    rw [← dist_eq_norm,dist_comm]
    obtain ⟨P,hP,pl,j,bound,par⟩ := S
    cases pl <;> simp_all [p,q,TurnPlane.stride,TurnPlane.outer,TurnPlane.firstOff,TurnPlane.lastOff,
      point,gridPoint_same _ (radius_pos ..).le]
  have hn : S.p ≠ S.q := by intro he; rw [he,sub_self,norm_zero] at hlength; linarith [radius_pos g (k+1)]
  obtain ⟨u,hu,he⟩ := roundBend_shadow S.port _ _ _ S.p S.q S.f S.h
    (show 0 ≤ 4*radius g (k+1) by linarith [radius_pos g (k+1)]) hn (by linarith [radius_pos g (k+1)]) t
  change (S.bend.run 0 t).2 = S.port (transverse S.p S.q u) at he
  rw [he,S.parent_iso.dist_eq]
  let ball := Metric.closedBall (point g k S.cell 0) (10*radius g (k+1))
  change transverse S.p S.q u ∈ ball
  apply (convex_closedBall ..).segment_subset (y:=S.q) (x:=S.p) _ _
  · rw [segment_eq_image_lineMap]
    exact ⟨u,hu,by rw [AffineMap.lineMap_apply_module]; rfl⟩
  all_goals rw [Metric.mem_closedBall]; obtain ⟨P,hP,pl,j,bound,par⟩ := S
  all_goals cases pl <;> simp_all [p,q,TurnPlane.stride,TurnPlane.outer,TurnPlane.firstOff,TurnPlane.lastOff,
    point,gridPoint_same _ (radius_pos ..).le]
  all_goals linarith [radius_pos g (k+1)]

theorem alignment :
    ∃ i : Fin 2, S.h = flip S.f i ∧ (∀ m ≠ i, S.p m = S.q m) ∧ 8*radius g (k+1) < ‖S.q-S.p‖ := by
  obtain ⟨P,hP,pl,j,bound,par⟩ := S
  cases pl with
  | outerLeft => exact ⟨_,rfl,BendOrigin.outer_sites g k j (-10)⟩
  | outerRight => exact ⟨_,rfl,BendOrigin.outer_sites g k j 10⟩
  | innerLeft =>
    refine ⟨0,?_,BendOrigin.inner_sites g k j 0 10 (by norm_num)⟩
    funext i
    by_cases hi : i=0 <;> simp [f,h,flip,hi]
  | innerRight => exact ⟨0,rfl,BendOrigin.inner_sites g k j (-10) 0 (by norm_num)⟩

private lemma offset_iso : FiberIso S.bend.run := by
  obtain ⟨i,hflip,haxis,hd⟩ := S.alignment
  have hn : S.p ≠ S.q := by intro h; rw [h,sub_self,norm_zero] at hd; linarith [radius_pos g (k+1)]
  let e := ‖S.q-S.p‖⁻¹ • (S.q-S.p)
  have he : ‖e‖=1 := by simp [e,norm_smul,sub_ne_zero.mpr (Ne.symm hn)]
  unfold bend
  rw [hflip]
  exact roundBend_iso S.port S.parent_iso _ _ _ _ _ _ _ (by cases S.plane <;> norm_num [TurnPlane.side]) he
    (reflect_axis _ i e he (fun j hj => by simp [e,PiLp.sub_apply,haxis j hj]))

private lemma inner_disk (hpl : S.plane.outer=false) (v : Space 2) (t : I) :
    dist (S.bend.run v t).2 (S.port (point g k S.cell 0)) ≤ ‖v‖ + 10*radius g (k+1) := by
  have h := (S.offset_iso t).dist_eq v 0
  rw [dist_zero_right] at h
  exact (dist_triangle _ (S.bend.run 0 t).2 _).trans (add_le_add
    ((projection_le _ _).trans_eq h) (S.inner_center hpl t))

/-- A collision of enlarged fresh bend disks identifies their parent, the
turnaround plane and the grid edge. -/
theorem eq_of_collision (T : FreshSite g k) {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1))
    (hw : ‖w‖ ≤ 7/2*radius g (k+1)) {s t : I} (hit : S.bend.run v s = T.bend.run w t) : S=T := by
  have hp := S.parent_eq_of_collision T v w s t hv hw hit
  have hh := same_birth_of_close S.tag T.tag (v:=v) (w:=w) (by linarith) (by linarith)
    (t:=s) (u:=t) (by rw [hit,dist_self]; linarith [radius_pos g (k+1)])
  have hpl : S.plane=T.plane := congrArg Prod.fst hh
  apply FreshSite.ext hp hpl
  by_contra hn
  cases ho : S.plane.outer
  · have hh := S.inner_disk ho v s
    have hj := T.inner_disk (hpl ▸ ho) w t
    rw [hit,hp] at hh
    have d₀ := dist_triangle_left (T.port (point g k S.cell 0)) (T.port (point g k T.cell 0))
      (T.bend.run w t).2
    rw [T.parent_iso.dist_eq] at d₀
    -- Cell centers are separated by 40s, also for diagonally separated cells.
    have centerGap : 40*radius g (k+1) ≤ dist (point g k S.cell 0) (point g k T.cell 0) := by
      simpa [point,transverse] using domino_separation (width g k) (radius_pos g (k+1)).le 0
        (A:=snake (width g k) S.cell) (B:=snake (width g k) S.cell)
        (C:=snake (width g k) T.cell) (D:=snake (width g k) T.cell) (Or.inl rfl) (Or.inl rfl)
        (fun x hx => by rcases hx with rfl|rfl <;> exact ⟨(snake_injective (width_pos ..)).ne hn,(snake_injective (width_pos ..)).ne hn⟩)
        (u:=0) (v:=0) (by norm_num [Icc]) (by norm_num [Icc])
    linarith [dist_comm (T.bend.run w t).2 (T.port (point g k S.cell 0)),
      dist_comm (T.bend.run w t).2 (T.port (point g k T.cell 0)),radius_pos g (k+1)]
  · obtain ⟨P,hP,pl,i,bi,pi⟩ := S
    obtain ⟨Q,hQ,pl',j,bj,pj⟩ := T
    dsimp at hp hpl hn ho
    subst Q; subst pl'
    have iso : Isometry P := by obtain ⟨a,rfl⟩ := (mem_windowPorts_iff g k _).mp hP; exact addressPort_isometry g k a
    have parityGap (start : ℕ) (ei : i%2=start) (ej : j%2=start) (plane side off : ℝ) (hs : side^2=1)
        (h : (outerBend g k i P plane side off).run v s = (outerBend g k j P plane side off).run w t) : False := by
      have e₁ : start + 2*(i/2)=i := by omega
      have e₂ : start + 2*(j/2)=j := by omega
      have gap := outer_turn_pair_gap g k start (i/2) (j/2) (by omega) P iso plane side off hs v w s t
      rw [e₁,e₂,h,dist_self] at gap
      linarith [radius_pos g (k+1)]
    cases pl
    · exact parityGap 1 (pi.1 rfl) (pj.1 rfl) _ _ _ (by norm_num [TurnPlane.side]) hit
    · exact parityGap 0 (pi.2 rfl) (pj.2 rfl) _ _ _ (by norm_num [TurnPlane.side]) hit
    · contradiction
    · contradiction

end FreshSite
end Shortcut.Tube
