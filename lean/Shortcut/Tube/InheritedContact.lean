/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.ParallelContact

/-! # Wide collisions between inherited bends from arbitrary parent windows -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

/-- A pulled turn uses a single parent-normal label throughout its traversal. -/
theorem inherited_label_fits (g : Regime) (k j : ℕ) (hj : j ≤ 2*multiplicity g k)
    (off : ℝ) (ho : |off| ≤ 10) (v : Space 2) (hv : ‖v‖ ≤ 7/2*radius g (k+1)) :
    ‖label g k j off v‖ ≤ radius g k := by
  have mag : ‖point g k j off‖ < 36/100*radius g k := gridPoint_inside g k j (by omega) ho
  have h := norm_add_le (point g k j off) (signedVec (trackSigns (width g k) j) v)
  rw [norm_signedVec] at h
  change ‖point g k j off + _‖ ≤ _
  linarith [radius_contract g k,radius_pos g k]

/-- Pulled/pulled induction case, allowing the two parent bends to be different.
Only radius-R uniqueness is used in the previous stage. The conclusion concerns
global child times and both closed enlarged child disks. -/
theorem inherited_bend_collision (g : Regime) (k : ℕ)
    (parent_unique : ∀ (v w : Space 2) (s t : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v s = stagePath g k w t → s=t)
    {A B C D : Port} {e : Bend A B} {f : Bend C D} {c d : Placement}
    (pe : (c,.bend e) ∈ stagePieces g k) (pf : (d,.bend f) ∈ stagePieces g k)
    {i j : ℕ} (hi : i ≤ 2*multiplicity g k) (hj : j ≤ 2*multiplicity g k)
    {a b : ℝ} (ha : |a| ≤ 10) (hb : |b| ≤ 10) {p q : Placement}
    (ce : (p,.bend (e.pull (label g k i a))) ∈ stagePieces g (k+1))
    (cf : (q,.bend (f.pull (label g k j b))) ∈ stagePieces g (k+1))
    {v w : Space 2} (hv : ‖v‖ ≤ 7/2*radius g (k+1)) (hw : ‖w‖ ≤ 7/2*radius g (k+1))
    {s t : I} (hit : stagePath g (k+1) v (p.time s) = stagePath g (k+1) w (q.time t)) :
    p.time s=q.time t ∧ v=w := by
  let V := label g k i a v
  let W := label g k j b w
  have hV : ‖V‖ ≤ radius g k := inherited_label_fits g k i hi a ha v hv
  have hW : ‖W‖ ≤ radius g k := inherited_label_fits g k j hj b hb w hw
  have hh := hit
  rw [stagePieces_run g (k+1) ce,stagePieces_run g (k+1) cf] at hh
  have raw : e.run V s = f.run W t := xyz_injective hh
  have ph : stagePath g k V (c.time s) = stagePath g k W (d.time t) := by
    rw [stagePieces_run g k pe,stagePieces_run g k pf]
    exact congrArg xyz raw
  have parentTime := parent_unique V W _ _ hV hW ph
  by_cases same : (c,Primitive.bend e) = (d,Primitive.bend f)
  · have sameMap (u : Space 2) (n : I) : e.run u n = f.run u n :=
      congrArg (fun piece : Piece => piece.2.run u n) same
    have hsame : e.run V s = e.run W t := raw.trans (sameMap W t).symm
    obtain ⟨O⟩ := stage_piece_bend_origin g k pe
    have hz := O.injective (x₁:=(s,V)) (x₂:=(t,W))
      ⟨trivial,by simpa using (show ‖V‖ ≤ 7*radius g k/2 by linarith [radius_pos g k])⟩
      ⟨trivial,by simpa using (show ‖W‖ ≤ 7*radius g k/2 by linarith [radius_pos g k])⟩ hsame
    obtain ⟨hst,hvw⟩ := Prod.mk.inj hz
    have ends (n : I) (hn : n=0 ∨ n=1) : p.time n=q.time n ∧ v=w := by
      have joint : stagePath g (k+1) v (p.time n) = stagePath g (k+1) w (q.time n) := by
        rw [stagePieces_run g (k+1) ce,stagePieces_run g (k+1) cf]
        apply congrArg xyz
        change e.run V n = f.run W n
        exact (congrArg (fun u => e.run u n) hvw).trans (sameMap W n)
      exact same_time_on_rods g (k+1) (stage_endpoint_on_rod g (k+1) ce hn)
        (stage_endpoint_on_rod g (k+1) cf hn) hv hw joint
    have first := ends 0 (.inl rfl)
    have last := ends 1 (.inr rfl)
    have eqwin := windows_eq_of_ends g (k+1) ce cf first.1 last.1
    have hpq : p=q := congrArg Prod.fst eqwin
    exact ⟨by rw [hpq,hst],first.2⟩
  · obtain ⟨edgeS,edgeT⟩ := stage_windows_endpoint g k pe pf same s t parentTime
    exact same_time_on_rods g (k+1) (stage_endpoint_on_rod g (k+1) ce edgeS)
      (stage_endpoint_on_rod g (k+1) cf edgeT) hv hw hit

end Shortcut.Tube
