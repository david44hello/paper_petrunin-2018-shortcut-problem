/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.RodFrame
public import Shortcut.Tube.OrientedOrigins

/-! # Arclength assembly of the full bidirectional stage path

The lists of joins below preserve the binary association of the actual
Path.trans traversal. Reversing a sweep reverses its middle branch *twice*.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube

/-- Join one forward/backward/forward sweep, including its whole time reversal.
The middle child supplies its reverse certificate on the way out and its
forward certificate when the entire sweep is reversed. -/
def SweepFrames.joinFive {a b c d e f : Space 2 → Space 3} {R : ℝ}
    {P : ∀ v, Path (a v) (b v)} {right : ∀ v, Path (b v) (c v)}
    {M : ∀ v, Path (d v) (c v)} {left : ∀ v, Path (d v) (e v)}
    {Q : ∀ v, Path (e v) (f v)}
    (first : SweepFrames R P) (middle : SweepFrames R M) (last : SweepFrames R Q)
    (rf : AxialRun R right 1 (-1)) (rr : AxialRun R (fun v => (right v).symm) 1 (-1))
    (lf : AxialRun R left (-1) 1) (lr : AxialRun R (fun v => (left v).symm) (-1) 1) :
    SweepFrames R (fun v => ((((P v).trans (right v)).trans (M v).symm).trans (left v)).trans (Q v)) where
  forward := ((((first.forward.trans rf).trans middle.reverse).trans lf).trans last.forward)
  reverse := by
    simp only [Path.trans_symm,Path.symm_symm]
    exact last.reverse.trans (lr.trans (middle.forward.trans (rr.trans first.reverse)))

/-- The sole analytic input for the bends, in their actual parent placement.
The certificate includes the forward and reverse paths at the current stage radius. -/
abbrev StageBendFrames (g : Regime) :=
  ∀ {k : ℕ} {A B : Port} {e : Bend A B} (O : BendOrigin g k e),
    BendFrames (radius g k) e O.plane.side

private theorem station_margins (g : Regime) (k : ℕ) :
    a k + 4*radius g k < 1/2 ∧ 1/2 < b k - 4*radius g k ∧
    c k + 4*radius g k < 1/2 ∧ 1/2 < d k - 4*radius g k := by
  have small (j : ℕ) : radius g j ≤ 1/10000 := by
    induction j with
    | zero => rfl
    | succ j ih => linarith [radius_contract g j,radius_pos g (j+1)]
  have h := planes_order k
  obtain ⟨_,ha,hA,_,hc,hC,_⟩ := h
  simp only [b,d]
  constructor <;> repeat' apply And.intro
  all_goals linarith only [small k,ha,hA,hc,hC]

/-- Assembly on any recursive sweep with its proven cut and orientation data. -/
private theorem assemble {g : Regime} {k : ℕ} (frames : StageBendFrames g)
    {J : Port → Port → Type} (draw : Draw J)
    (safeLeaf orientLeaf : ∀ {A B}, J A B → Prop) (lo hi : ℝ → Prop)
    (low : ∀ t, lo t → t < 1/2) (high : ∀ t, hi t → 1/2 < t)
    (leg : ∀ {A B} (l : J A B), safeLeaf l → Isometry A → Isometry B → orientLeaf l →
      ∀ x y : ℝ, x < 1/2 → 1/2 < y →
        Nonempty (SweepFrames (radius g k) (fun v => (draw l x y v).map continuous_xyz)))
    {A B} (s : Sweep J A B) (safe : s.Check safeLeaf lo hi)
    (orient : s.OrientedOrigins g k orientLeaf)
    (x y : ℝ) (hx : x < 1/2) (hy : 1/2 < y) :
    Nonempty (SweepFrames (radius g k) (fun v => (s.run draw x y v).map continuous_xyz)) := by
  induction s generalizing x y with
  | one l => exact leg l safe orient.1 orient.2.1 orient.2.2 x y hx hy
  | three a r m l c ha hm hc =>
    obtain ⟨sa,sr,sm,sl,sc⟩ := safe
    obtain ⟨oa,⟨R,hR⟩,om,⟨L,hL⟩,oc⟩ := orient
    obtain ⟨A⟩ := ha sa oa x r.station hx (high _ sr)
    obtain ⟨M⟩ := hm sm om l.station r.station (low _ sl) (high _ sr)
    obtain ⟨C⟩ := hc sc oc l.station y (low _ sl) hy
    have Rf := frames R
    have Lf := frames L
    rw [hR] at Rf
    rw [hL] at Lf
    have fl : AxialRun (radius g k) (bendWorld l) (-1) 1 := by simpa only [neg_neg] using Lf.forward
    have rl : AxialRun (radius g k) (fun v => (bendWorld l v).symm) (-1) 1 := by simpa only [neg_neg] using Lf.reverse
    have joined := SweepFrames.joinFive A M C Rf.forward Rf.reverse fl rl
    exact ⟨by simpa only [Sweep.run,Path.map_trans,Path.map_symm,bendWorld] using joined⟩

/-- The actual stage in both orientations, built from the bend certificates
alone. Rod isometries, rod lengths, correct cut order, turn signs and matching
end disks all come from the construction. -/
theorem stageFrames_nonempty (g : Regime) (frames : StageBendFrames g) (k : ℕ) :
    Nonempty (SweepFrames (radius g k) (stagePath g k)) := by
  obtain ⟨al,br,cl,dr⟩ := station_margins g k
  apply assemble frames (fun l => l.run Rod.run) (innerSafe g k) (OrientedInnerOrigins g k)
    _ _ (fun t ht => lt_of_le_of_lt ht al) (fun t ht => lt_of_lt_of_le br ht) _
    (stages g k).itinerary (stages_safe g k) (stages_oriented_origins g k) 0 1 (by norm_num) (by norm_num)
  intro A B l hsafe _ _ horient x y hx hy
  apply assemble frames Rod.run (fun _ => True) (fun _ => True)
    _ _ (fun t ht => lt_of_le_of_lt ht cl) (fun t ht => lt_of_lt_of_le dr ht) _ l hsafe horient x y hx hy
  intro A B rod _ hA _ _ x y hx hy
  cases rod
  exact ⟨rodSweepFrames _ hA _ x y (radius_pos g k) (hx.trans hy)⟩

/-- Bidirectional stage assembly from the bend families supplied by the chair. -/
def stageFrames_of_bendFrames (g : Regime) (frames : StageBendFrames g) (k : ℕ) :
    SweepFrames (radius g k) (stagePath g k) :=
  Classical.choice (stageFrames_nonempty g frames k)


end Shortcut.Tube
