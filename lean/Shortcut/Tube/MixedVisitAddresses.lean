/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedContacts
public import Shortcut.Tube.Addresses

/-! # Resolving a mixed visit to its actual transverse parent address -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

open Set
open scoped unitInterval

/-- The port of every rod occurrence of the recursive stage has a finite
cell-and-lane address, including rods inherited through backward blocks. -/
theorem rail_has_address (g : Regime) (k : ℕ) (r : Rail)
    (hr : r ∈ outerRails (stages g k).itinerary 0 1) :
    ∃ a : Address g k, r.port = addressPort g k a := by
  induction k generalizing r with
  | zero =>
    have h : r = ⟨basePort,0,1⟩ := by simpa [stages,innerRails,outerRails] using hr
    exact ⟨(),by rw [h]; rfl⟩
  | succ k ih =>
    obtain ⟨i,hi,p,hp,hc⟩ := advance_rail g k _ 0 1 r hr
    obtain ⟨a,ha⟩ := ih p hp
    let j : StageCell g k := ⟨i,by omega⟩
    rcases hc with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩
    · exact ⟨(a,j,Lane.left), by rw [he,ha]; rfl⟩
    · exact ⟨(a,j,Lane.middle), by rw [he,ha]; rfl⟩
    · exact ⟨(a,j,Lane.right), by rw [he,ha]; rfl⟩

/-- A nearby actual previous-stage rod is the origin of the turn. -/
theorem rail_port_eq_of_close (g : Regime) (k : ℕ) {p q : Rail}
    (hp : p ∈ outerRails (stages g k).itinerary 0 1)
    (hq : q ∈ outerRails (stages g k).itinerary 0 1)
    (h : dist (p.port 0) (q.port 0) < radius g k) : p.port = q.port := by
  obtain ⟨a,ha⟩ := rail_has_address g k p hp
  obtain ⟨b,hb⟩ := rail_has_address g k q hq
  rw [ha,hb] at h ⊢
  by_contra ne
  have hgap := address_center_gap g k (fun eq ↦ ne (congrArg (addressPort g k) eq))
  linarith [radius_pos g k]

/-- For a turn on a genuine parent rod, a short chord to a child rod forces
one of its two incident outer labels. This compares different times and even
allows the enlarged disks used in the short-chord argument. -/
theorem short_outer_to_actual_rail (g : Regime) (k j : ℕ) (hj : j < 2*multiplicity g k)
    (p : Rail) (hp : p ∈ outerRails (stages g k).itinerary 0 1) (high : Bool) (r : Rail)
    (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1) (x : ℝ) (hx : x ∈ Icc r.lo r.hi)
    (v w : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1)) (t : I) :
    let off : ℝ := if high then 10 else -10
    let plane := if high then b (k+1) else a (k+1)
    let side : ℝ := if high then 1 else -1
    let e := outerBend g k j p.port plane side off
    dist (xyz (e.run v t)) (xyz (x,r.port w)) < 5*radius g (k+1) →
      r.port = p.port.comp (label g k j off) ∨ r.port = p.port.comp (label g k (j+1) off) := by
  intro off plane side e hc
  obtain ⟨a,ha⟩ := rail_has_address g k p hp
  have his : Isometry p.port := ha ▸ addressPort_isometry g k a
  obtain ⟨m,_,Q,hQ,hnear,he,hcells⟩ := outer_mixed_localization g k j hj p.port his high r hr
    x hx v w hv hw t hc
  have heq := rail_port_eq_of_close g k hp hQ hnear
  rw [← heq] at he
  rcases hcells heq.symm with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he

end Shortcut.Tube
