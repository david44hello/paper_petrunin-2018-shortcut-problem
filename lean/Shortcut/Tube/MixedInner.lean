/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedVisitAddresses

/-! # Actual inner-turn / longitudinal-window contacts -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

def innerStart (high : Bool) : ℝ := if high then -10 else 0
def innerFrame (g : Regime) (k j : ℕ) (high : Bool) : Signs :=
  if high then trackSigns (width g k) j else flip (trackSigns (width g k) j) 0

/-- The two turns used by the inner tripling, with their actual endpoint ports. -/
def innerBend (g : Regime) (k j : ℕ) (P : Port) (high : Bool) :=
  let a := innerStart high
  let f := innerFrame g k j high
  roundBend P (if high then d (k+1) else c (k+1)) (if high then 1 else -1)
    (4*radius g (k+1)) (point g k j a) (point g k j (a+10)) f (flip f 0)

/-- Even on the enlarged normal disks, a fresh inner turn on an actual parent
rod can meet a child rod only on one of its two shared endpoint disks. The
conclusion identifies the rod port, the longitudinal cut and the normal label. -/
theorem inner_turn_actual_contact (g : Regime) (k j : ℕ) (hj : j ≤ 2*multiplicity g k)
    (p : Rail) (hp : p ∈ outerRails (stages g k).itinerary 0 1)
    (r : Rail) (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1)
    (high : Bool) (x : ℝ) (hx : x ∈ Icc r.lo r.hi) (v w : Space 2)
    (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1)) (t : I) :
    let f := innerFrame g k j high
    let lo := innerStart high
    let e := innerBend g k j p.port high
    e.run v t = (x,r.port w) →
    x=e.station ∧ v=w ∧
      ((t=0 ∧ r.port=p.port.comp (slot (point g k j lo) f)) ∨
       (t=1 ∧ r.port=p.port.comp (slot (point g k j (lo+10)) (flip f 0)))) := by
  intro f lo e hit
  let s := radius g (k+1)
  let side : ℝ := if high then 1 else -1
  let plane := if high then d (k+1) else c (k+1)
  have hsp : 0 < s := radius_pos ..
  have h0 : lo = -10 ∨ lo = 0 := by cases high <;> simp [lo,innerStart]
  have hlo : |lo| ≤ 10 := by rcases h0 with h|h <;> rw [h] <;> norm_num
  have hhi : |lo+10| ≤ 10 := by rcases h0 with h|h <;> rw [h] <;> norm_num
  have hs : side^2=1 := by cases high <;> norm_num [side]
  have hside : |side| ≤ 1 := by cases high <;> norm_num [side]
  obtain ⟨a,ha⟩ := rail_has_address g k p hp
  have his : Isometry p.port := ha ▸ addressPort_isometry g k a
  have hc : dist (xyz (e.run v t)) (xyz (x,r.port w)) < 5*s := by rw [hit,dist_self]; positivity
  obtain ⟨m,_,Q,hQ,hclass,hn⟩ := fresh_turn_close_parent g k r hr p.port his plane side
    (point g k j lo) (point g k j (lo+10)) f (flip f 0) hside
    (gridPoint_inside g k j (by omega) hlo).le (gridPoint_inside g k j (by omega) hhi).le x v w hv hw t hc
  have heq := rail_port_eq_of_close g k hp hQ hn
  rw [← heq] at hclass
  have exclude (val : ℝ) (F : Signs) (hval : |val| ≤ 10)
      (hl : r.port = p.port.comp (slot (point g k m val) F))
      (h : m≠j ∨ (lo = -10 ∧ val = 10) ∨ (lo = 0 ∧ val = -10)) : False := by
    have hgap := inner_turn_rail_gap g k j m p.port his plane side lo val f F hs h0 hval h x v w t
    have hhit := hit
    rw [hl] at hhit
    change e.run v t = (x,p.port (slot (point g k m val) F w)) at hhit
    change 10*s-‖v‖-‖w‖ ≤ dist (xyz (e.run v t)) (xyz (x,p.port (slot (point g k m val) F w))) at hgap
    rw [hhit,dist_self] at hgap
    change ‖v‖ ≤ 7/2*s at hv
    change ‖w‖ ≤ 7/2*s at hw
    linarith
  have hm : m=j := by
    by_contra hm
    rcases hclass with ⟨hl,_⟩|⟨hl,_,_⟩|⟨hl,_⟩ <;> exact exclude _ _ (by norm_num) hl (Or.inl hm)
  subst m
  have hd : dist (point g k j lo) (point g k j (lo+10)) = 10*s := by
    simpa [point,s,show lo-(lo+10) = -10 by ring] using
      gridPoint_same (width g k) hsp.le (snake (width g k) j) lo (lo+10)
  have hrad : ‖v‖ < 4*s := by change ‖v‖ ≤ 7/2*s at hv; linarith
  have huv : ‖v‖+‖w‖ < dist (point g k j lo) (point g k j (lo+10)) := by
    change ‖v‖ ≤ 7/2*s at hv; change ‖w‖ ≤ 7/2*s at hw; rw [hd]; linarith
  have contact (out : Bool)
      (hl : r.port = p.port.comp (if out then slot (point g k j (lo+10)) (flip f 0) else slot (point g k j lo) f))
      (hcut : side*(x-(plane-side*(4*s))) ≤ 0) : t=(if out then 1 else 0) ∧ x=e.station ∧ v=w := by
    apply (roundBend_incident_contact p.port his.injective plane side (4*s) _ _ f (flip f 0) hs
      out hrad huv x hcut t).mp
    rw [← show e.run v t = (roundBend p.port plane side (4*s) _ _ f (flip f 0)).run v t from rfl]
    rw [hit,hl]; rfl
  have flip₂ (F : Signs) : flip (flip F 0) 0 = F := by
    funext i; by_cases he : i=0 <;> simp [flip,he]
  cases high
  · have hs' : side = -1 := rfl
    have hc' : plane = c (k+1) := rfl
    have hl' : lo = 0 := rfl
    rcases hclass with ⟨hl,_⟩|⟨hl,hL,_⟩|⟨hl,hL⟩
    · exact (exclude (-10) _ (by norm_num) hl (Or.inr (Or.inr ⟨hl',rfl⟩))).elim
    · have hZ := contact false hl (by rw [hs',hc']; dsimp [s]; linarith [hx.1])
      exact ⟨hZ.2.1,hZ.2.2,Or.inl ⟨hZ.1,hl⟩⟩
    · have hl'' : r.port = p.port.comp (slot (point g k j (lo+10)) (flip f 0)) := by
        simpa [f,lo,innerFrame,innerStart,flip₂,label] using hl
      have hZ := contact true hl'' (by rw [hs',hc']; dsimp [s]; linarith [hx.1])
      exact ⟨hZ.2.1,hZ.2.2,Or.inr ⟨hZ.1,hl''⟩⟩
  · have hs' : side = 1 := rfl
    have hd' : plane = d (k+1) := rfl
    have hl' : lo = -10 := rfl
    rcases hclass with ⟨hl,hU⟩|⟨hl,_,hU⟩|⟨hl,_⟩
    · have hZ := contact false hl (by rw [hs',hd']; dsimp [s]; linarith [hx.2])
      exact ⟨hZ.2.1,hZ.2.2,Or.inl ⟨hZ.1,hl⟩⟩
    · have hl'' : r.port = p.port.comp (slot (point g k j (lo+10)) (flip f 0)) := by
        simpa [f,lo,innerFrame,innerStart] using hl
      have hZ := contact true hl'' (by rw [hs',hd']; dsimp [s]; linarith [hx.2])
      exact ⟨hZ.2.1,hZ.2.2,Or.inr ⟨hZ.1,hl''⟩⟩
    · exact (exclude 10 _ (by norm_num) hl (Or.inr (Or.inl ⟨hl',rfl⟩))).elim

end Shortcut.Tube
