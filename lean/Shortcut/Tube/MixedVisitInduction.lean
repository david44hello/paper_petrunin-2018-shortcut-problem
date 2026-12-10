/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.MixedTurnOrigins
public import Shortcut.Tube.MixedOuter
public import Shortcut.Tube.MixedInner
public import Shortcut.Tube.MixedEndpointTimes
import all Shortcut.Tube.RodSeparation

/-! # The mixed rod/bend branch of stage injectivity

The only induction hypothesis is unique time on the previous, ordinary-width
stage. The conclusion applies on the enlarged child tube and uses the
chronological windows of the actual two-level substitution.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

private def bendAt (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs)
    (v : Space 2) (t : I) : Cylinder := (roundBend P plane side rad p q f g).run v t

private def endOnCollision (r : Rail) (x : ℝ) (v w : Space 2) (t : I) : Primitive → Prop
  | .rod _ _ _ => True
  | .bend e => e.run v t = (x,r.port w) → t=0 ∨ t=1

/-- An actual rod/turn collision has to lie at a primitive endpoint of the turn.
The parent is used only for a retained turn; the four fresh-turn cases are
unconditional. -/
theorem mixed_bend_endpoint (g : Regime) (k : ℕ)
    (uniqueParent : ∀ v w : Space 2, ∀ s t : I, ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {A B : Port} {e : Bend A B} {π : Placement} (he : (π,.bend e) ∈ stagePieces g (k+1))
    {r : Rail} (hr : r ∈ outerRails (stages g (k+1)).itinerary 0 1)
    {x : ℝ} (hx : x ∈ Icc r.lo r.hi) {v w : Space 2}
    (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1)) (t : I)
    (hit : e.run v t = (x,r.port w)) : t=0 ∨ t=1 := by
  have cover {z : Primitive} (step : TurnStep g k (stagePieces g k) z) :
      endOnCollision r x v w t z := by
    cases step with
    | pullInner E h j hj right =>
      obtain ⟨T,hT⟩ := h
      intro hhit
      exact (inherited_turn_rod_endpoints g k uniqueParent hT hj
        (show |(if right then (10:ℝ) else -10)| ≤ 10 by cases right <;> norm_num)
        hr hv hw t hx hhit).1
    | pullOuter E h right =>
      obtain ⟨T,hT⟩ := h
      cases right <;> intro hhit
      · exact (inherited_turn_rod_endpoints g k uniqueParent hT (Nat.zero_le _)
          (by norm_num : |(-10:ℝ)| ≤ 10) hr hv hw t hx hhit).1
      · exact (inherited_turn_rod_endpoints g k uniqueParent hT (by rw [lastIndex_eq]; omega)
          (by norm_num : |(10:ℝ)| ≤ 10) hr hv hw t hx hhit).1
    | innerRight P h j hj =>
      obtain ⟨X,Y,T,hT⟩ := h
      have hp := (mem_rod_window_iff g k ⟨P,X,Y⟩).mp ⟨T,hT⟩
      intro hhit
      have hc := inner_turn_actual_contact g k j hj _ hp r hr true x hx v w hv hw t
      apply (hc ?_).2.2.imp And.left And.left
      change bendAt P (d (k+1)) 1 (4*radius g (k+1)) (point g k j (-10))
        (point g k j ((-10:ℝ)+10)) (trackSigns (width g k) j) (flip (trackSigns (width g k) j) 0) v t = _
      rw [neg_add_cancel]; exact hhit
    | innerLeft P h j hj =>
      obtain ⟨X,Y,T,hT⟩ := h
      have hp := (mem_rod_window_iff g k ⟨P,X,Y⟩).mp ⟨T,hT⟩
      intro hhit
      have hflip (F : Signs) : flip (flip F 0) 0 = F := by
        funext i; by_cases h : i=0 <;> simp [flip,h]
      have hc := inner_turn_actual_contact g k j hj _ hp r hr false x hx v w hv hw t
      apply (hc ?_).2.2.imp And.left And.left
      change bendAt P (c (k+1)) (-1) (4*radius g (k+1)) (point g k j 0)
        (point g k j ((0:ℝ)+10)) (flip (trackSigns (width g k) j) 0)
        (flip (flip (trackSigns (width g k) j) 0) 0) v t = _
      rw [zero_add,hflip]; exact hhit
    | outerRight P h j hj even =>
      obtain ⟨X,Y,T,hT⟩ := h
      have hp := (mem_rod_window_iff g k ⟨P,X,Y⟩).mp ⟨T,hT⟩
      exact fun hh ↦ (outer_turn_actual_contact g k j hj _ hp true even r hr x hx v w hv hw t hh).2.2.imp And.left And.left
    | outerLeft P h j hj odd =>
      obtain ⟨X,Y,T,hT⟩ := h
      have hp := (mem_rod_window_iff g k ⟨P,X,Y⟩).mp ⟨T,hT⟩
      exact fun hh ↦ (outer_turn_actual_contact g k j hj _ hp false odd r hr x hx v w hv hw t hh).2.2.imp And.left And.left
  exact cover (stage_bend_step g k e π he) hit

/-- The mixed primitive pair in the global injectivity induction. No
child-level separation estimate or chronological matching is assumed. -/
theorem stage_mixed_unique_time (g : Regime) (k : ℕ)
    (uniqueParent : ∀ v w : Space 2, ∀ s t : I, ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {A B P : Port} {e : Bend A B} {π ρ : Placement} {x y : ℝ}
    (hb : (π,.bend e) ∈ stagePieces g (k+1)) (hr : (ρ,.rod P x y) ∈ stagePieces g (k+1))
    (s t : I) {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1))
    (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    (hit : stagePath g (k+1) v (π.time s) = stagePath g (k+1) w (ρ.time t)) :
    π.time s = ρ.time t ∧ v=w := by
  let r : Rail := ⟨P,x,y⟩
  have hrail : r ∈ outerRails (stages g (k+1)).itinerary 0 1 :=
    (mem_rod_window_iff _ _ _).mp ⟨ρ,hr⟩
  have hxy := stage_rail_extents _ _ r hrail
  have hle : x ≤ y := by dsimp [r] at hxy; linarith
  let z := AffineMap.lineMap x y (t:ℝ)
  have hz : z ∈ Icc r.lo r.hi := by
    rw [show Icc r.lo r.hi = segment ℝ x y from (segment_eq_Icc hle).symm,segment_eq_image_lineMap]
    exact ⟨t,t.property,rfl⟩
  have he := hit
  rw [stagePieces_run _ _ hb,stagePieces_run _ _ hr,rod_eval] at he
  have hEnd := mixed_bend_endpoint g k uniqueParent hb hrail hz hv hw s (xyz_injective he)
  exact same_time_on_rods g (k+1) (stage_endpoint_on_rod _ _ hb hEnd)
    ⟨ρ,P,x,y,t,hr,rfl⟩ hv hw hit

end Shortcut.Tube
