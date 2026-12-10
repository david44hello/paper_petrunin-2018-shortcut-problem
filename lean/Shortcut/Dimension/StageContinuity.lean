/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Construction
public import Shortcut.Dimension.CompactRouting
public import Shortcut.Dimension.Projection

/-! # Joint continuity and time projection for the explicit finite stages -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set Metric

open SweepGeometry
open scoped unitInterval

private abbrev NiceInner {A B} (l : Inner A B) := All (fun _ => True) l
private abbrev NiceOuter {A B} (l : Outer A B) := All NiceInner l

private theorem pass_nice (g : Regime) (k j : ℕ) {A B} (l : Inner A B) (hl : NiceInner l) :
    NiceInner (innerPass g k j l) := by
  apply all_subst _ _ _ _ _ hl
  intro A B r _
  cases r
  exact ⟨trivial,roundBend_ok _ _ _ _ _ _ _ _,trivial,roundBend_ok _ _ _ _ _ _ _ _,trivial⟩

private theorem snake_nice (g : Regime) (k : ℕ) {A B} (l : Inner A B) (hl : NiceInner l)
    (m j : ℕ) : NiceOuter (snakePass g k l m j) := by
  induction m generalizing j with
  | zero => exact pass_nice g k j l hl
  | succ m ih => exact ⟨pass_nice g k j l hl,roundBend_ok _ _ _ _ _ _ _ _,pass_nice g k (j+1) l hl,
      roundBend_ok _ _ _ _ _ _ _ _,ih _⟩

private theorem stages_nice (g : Regime) (k : ℕ) : NiceOuter (stages g k).itinerary := by
  induction k with
  | zero => trivial
  | succ k ih => exact all_subst _ _ _ (fun l h => snake_nice g k l h _ _) _ ih

/-- Joint continuity holds for all offsets, including outside the closed stage disk. -/
theorem continuous_stagePath (g : Regime) (k : ℕ) :
    Continuous (fun z : Space 2 × I => stagePath g k z.1 z.2) := by
  have h := joint_run NiceInner (fun l => l.run Rod.run)
    (fun l hl x y => joint_run (fun _ => True) Rod.run
      (fun r _ => joint_rod r) l hl x y) _ (stages_nice g k) 0 1
  exact h.map continuous_xyz

/-- The time coordinate descends through the compact disk-times-interval
parametrization. The time is unique in each fiber. -/
theorem exists_continuous_timeProjection (g : Regime) (k : ℕ)
    (hsep : ∀ (v w : Space 2) (t u : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
      stagePath g k v t = stagePath g k w u → t = u) :
    ∃ θ : C(stageTube g k, I), ∀ (v : Space 2) (hv : ‖v‖ ≤ radius g k) (t : I),
      θ ⟨stagePath g k v t, v,hv,t,rfl⟩ = t := by
  classical
  let D := closedBall (0 : Space 2) (radius g k)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let F (z : D × I) : stageTube g k :=
    ⟨stagePath g k z.1.val z.2,z.1.val,mem_closedBall_zero_iff.mp z.1.property,z.2,rfl⟩
  have hF : Continuous F := ((continuous_stagePath g k).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have hsur : Function.Surjective F := by
    rintro ⟨_,v,hv,t,rfl⟩
    exact ⟨(⟨v,mem_closedBall_zero_iff.mpr hv⟩,t),rfl⟩
  have ht (z w : D × I) (he : F z = F w) : z.2 = w.2 :=
    hsep z.1.val w.1.val z.2 w.2 (mem_closedBall_zero_iff.mp z.1.property)
      (mem_closedBall_zero_iff.mp w.1.property) (congrArg Subtype.val he)
  obtain ⟨θ,hθ⟩ := compact_timeProjection F hF hsur ht
  exact ⟨θ,fun v hv t => hθ (⟨v,mem_closedBall_zero_iff.mpr hv⟩,t)⟩

end Shortcut.Tube
