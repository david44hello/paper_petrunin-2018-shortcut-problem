/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Itinerary
public import Shortcut.Dimension.StageCaps
public import Shortcut.Tree.Variable
public import Shortcut.Metric.Embedding

/-! # From separation of the concrete stage disks to the two shortcut bounds -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval ENNReal

def limitSet (g : Regime) : Set (Space 3) := ⋂ k, stageTube g k

/-- These tests refer directly to the existing recursive stage path and its
normal disks, with no choice of projection or ordered cut family. -/
structure DiskSeparation (g : Regime) (k : ℕ) : Prop where
  unique_time : ∀ (v w : Space 2) (s t : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
    stagePath g k v s = stagePath g k w t → s = t
  short_chord : ∀ (v w : Space 2) (s t : I), ‖v‖ ≤ radius g k → ‖w‖ ≤ radius g k →
    dist (stagePath g k v s) (stagePath g k w t) < 5*radius g k →
    ∀ u ∈ uIcc (s:ℝ) (t:ℝ),
      |Itinerary.stageAxisFor g k u - (stagePath g k w t) 0| ≤ 20*radius g k

theorem height_lipschitz : LipschitzWith 1 (fun z : Space 3 => z 0) := by
  intro x y
  simpa only [ENNReal.coe_one,one_mul] using PiLp.edist_apply_le x y (0:Fin 3)

/-- Compactness descends the time coordinate to the actual limit set.  The
finite itinerary theorem then supplies the entire ordered family of cuts. -/
def axisOfDiskSeparation (g : Regime) (k : ℕ) (D : DiskSeparation g (k+1)) :
    Tree.AxisStage (limitSet g) (fun z => z 0) (a k+20*radius g k) (b k-20*radius g k)
      (a (k+1)) (b (k+1)) (20*radius g (k+1)) (ENNReal.ofReal (5*radius g (k+1)))
      (multiplicity g k+1) := by
  classical
  let S := stageTube g (k+1)
  let K := limitSet g
  have sub : K ⊆ S := iInter_subset _ _
  let θ := (exists_continuous_timeProjection g (k+1) D.unique_time).choose
  have proj := (exists_continuous_timeProjection g (k+1) D.unique_time).choose_spec
  let f (x : Space 3) : ℝ := if h : x ∈ S then (θ ⟨x,h⟩ : ℝ) else 0
  have fe (x : S) : f x = θ x := by simp [f,x.property]
  have fc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j (x : K) : S := ⟨x, sub x.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (θ.continuous.comp hj)).congr (fun x => (fe (j x)).symm)
  refine ⟨1,f,Itinerary.stageAxisFor g (k+1),fc,?_,?_,?_⟩
  · intro x hx
    rw [show f x = θ ⟨x,sub hx⟩ from fe ⟨x,sub hx⟩]
    exact (θ ⟨x,sub hx⟩).property
  · intro x hx y hy hs u hu
    obtain ⟨v,hv,s,hx'⟩ := sub hx
    obtain ⟨w,hw,t,hy'⟩ := sub hy
    subst x y
    have fx : f (stagePath g (k+1) v s) = s := (fe ⟨_,v,hv,s,rfl⟩).trans (congrArg Subtype.val (proj v hv s))
    have fy : f (stagePath g (k+1) w t) = t := (fe ⟨_,w,hw,t,rfl⟩).trans (congrArg Subtype.val (proj w hw t))
    rw [fx,fy] at hu
    rw [edist_dist] at hs
    exact D.short_chord v w s t hv hw ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hs) u hu
  · intro s hs t ht st cross
    exact Itinerary.outer_itinerary g k hs ht st cross

/-- Fixed-scale assembly on the explicit intersection. -/
theorem fixed_limit_of_disk_separation (D : ∀ k, DiskSeparation .fixed (k+1)) :
    ∃ p ∈ limitSet .fixed, ∃ q ∈ limitSet .fixed, p 0 = 0 ∧ q 0 = 1 ∧
      ENNReal.ofReal (5/1000000000) ≤ shortcutDist (limitSet .fixed) p q := by
  obtain ⟨hc,_,_,p,hp,q,hq,left,right⟩ := explicit_nested_limit .fixed
  exact ⟨p,hp,q,hq,left,right,
    (Tree.fixed_axis_lower_bound hc.isClosed hp hq height_lipschitz.continuous.continuousOn left right
      (fun k => axisOfDiskSeparation .fixed k (D k))).2⟩

/-- Variable-scale assembly uses its own first radius and branching recurrence. -/
theorem varying_limit_of_disk_separation (D : ∀ k, DiskSeparation .varying (k+1)) :
    ∃ p ∈ limitSet .varying, ∃ q ∈ limitSet .varying, p 0 = 0 ∧ q 0 = 1 ∧
      ENNReal.ofReal (5/2000000000) ≤ shortcutDist (limitSet .varying) p q := by
  obtain ⟨hc,_,_,p,hp,q,hq,left,right⟩ := explicit_nested_limit .varying
  exact ⟨p,hp,q,hq,left,right,
    (Tree.variable_axis_lower_bound hc.isClosed hp hq height_lipschitz.continuous.continuousOn left right
      (fun k => axisOfDiskSeparation .varying k (D k))).2⟩

end Shortcut.Tube
