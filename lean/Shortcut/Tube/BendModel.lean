/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.BendBasis
public import Shortcut.Tube.CanonicalRun
import Mathlib.Tactic.Module

/-! # The actual routed bend in recentered canonical coordinates

The source and destination quarter circles run towards the plateau. Reversing
the assembled path swaps those arcs, reverses the plateau, and changes the
association of the two path concatenations.
-/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.BendBasis
open scoped unitInterval RealInnerProductSpace

private def place2 (B : BendBasis) (a b : ℝ) : Space 2 :=
  B.p + B.U (B.o + !₂[a,b])

private def place3 (B : BendBasis) (x side : ℝ) (z : Space 3) : Cylinder :=
  (x + side*z 0, B.p + B.U (B.o + firstTwo z))

private theorem at_entry (B : BendBasis) (v : Space 2) :
    slot B.p B.f (B.off v) = place2 B (B.V v 0) (B.V v 1) := by
  have h : (!₂[B.V v 0,B.V v 1] : Space 2) = B.V v := by ext i; fin_cases i <;> rfl
  change B.p + signedVec B.f (B.off v) = _
  rw [B.entry_vec, place2,h]

private theorem at_exit (B : BendBasis) (v : Space 2) :
    slot B.q B.g (B.off v) = place2 B (B.span-B.V v 0) (B.V v 1) := by
  change B.q + signedVec B.g (B.off v) = _
  rw [B.q_eq,B.exit_vec,B.entry_coord,place2,add_assoc,← map_add]
  congr 2
  ext i
  fin_cases i <;> simp [span]; ring

private theorem along_step (B : BendBasis) (a b h : ℝ) :
    place2 B a b + h • B.dir = place2 B (a+h) b := by
  rw [place2,place2,← B.axis_vec,← map_smul,add_assoc,← map_add,add_assoc]
  congr 3
  ext i; fin_cases i <;> simp

private theorem place_segment (B : BendBasis) (x side : ℝ) (p q : Space 3) (t : I) :
    AffineMap.lineMap (place3 B x side p) (place3 B x side q) (t:ℝ) =
      place3 B x side (AffineMap.lineMap p q (t:ℝ)) := by
  have h : firstTwo ((1-(t:ℝ)) • p + (t:ℝ) • q) = (1-(t:ℝ)) • firstTwo p + (t:ℝ) • firstTwo q := by
    ext i; fin_cases i <;> simp [firstTwo]
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  apply Prod.ext
  · simp [place3]; ring
  · change (1-(t:ℝ)) • (B.p+_) + (t:ℝ) • (B.p+_) = B.p+B.U (B.o+firstTwo _)
    rw [h]
    simp only [map_add,map_smul]
    module

private abbrev inputRadius (B : BendBasis) (r : ℝ) (v : Space 2) := r-⟪signedVec B.f (B.off v),B.dir⟫

private theorem inputRadius_eq (B : BendBasis) (r : ℝ) (v : Space 2) :
    inputRadius B r v = B.rad r - B.V v 0 := by
  unfold inputRadius rad
  rw [B.radial]; ring

private theorem enter_model (B : BendBasis) (x side r : ℝ) (v : Space 2) (t : I) :
    quarter x side (inputRadius B r v) (slot B.p B.f (B.off v)) B.dir t =
      place3 B x side (Canonical.enter (B.rad r) (B.V v) t) := by
  let θ := (t:ℝ)*(Real.pi/2)
  apply Prod.ext
  · change x+side*(inputRadius B r v)*Real.sin θ = x+side*((B.rad r-B.V v 0)*Real.sin θ)
    rw [inputRadius_eq]; ring
  · change slot B.p B.f (B.off v) + ((inputRadius B r v)*(1-Real.cos θ)) • B.dir =
      place2 B (B.rad r-(B.rad r-B.V v 0)*Real.cos θ) (B.V v 1)
    rw [at_entry,along_step,inputRadius_eq]
    congr 1; ring

private theorem leave_model (B : BendBasis) (x side r : ℝ) (v : Space 2) (t : I) :
    quarter x side (inputRadius B r v) (slot B.q B.g (B.off v)) (-B.dir) t =
      place3 B x side (Canonical.leave (B.rad r) B.span (B.V v) t) := by
  let θ := (t:ℝ)*(Real.pi/2)
  apply Prod.ext
  · change x+side*(inputRadius B r v)*Real.sin θ = x+side*((B.rad r-B.V v 0)*Real.sin θ)
    rw [inputRadius_eq]; ring
  · change slot B.q B.g (B.off v) + ((inputRadius B r v)*(1-Real.cos θ)) • (-B.dir) =
      place2 B (B.span-B.rad r+(B.rad r-B.V v 0)*Real.cos θ) (B.V v 1)
    rw [at_exit,smul_neg,← neg_smul,along_step,inputRadius_eq]
    congr 1; ring

private def assemble (right : Bool) (x side r : ℝ) (p q d₁ d₂ : Space 2) (t : I) : Cylinder :=
  let en := quarter x side r p d₁
  let ex := quarter x side r q d₂
  let mid := Path.segment (x+side*r,p+r • d₁) (x+side*r,q+r • d₂)
  if right then (en.trans (mid.trans ex.symm)) t else ((en.trans mid).trans ex.symm) t

private theorem compose_model {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c : X} {A B C : Y} (F : Y → X) {p : Path a b} {q : Path b c}
    {p' : Path A B} {q' : Path B C} (hp : ∀ t, p t = F (p' t)) (hq : ∀ t, q t = F (q' t)) :
    ∀ t, (p.trans q) t = F ((p'.trans q') t) := by
  intro t
  simp only [Path.trans_apply]
  split <;> first | exact hp _ | exact hq _

private theorem assembled_model (B : BendBasis) (x side r : ℝ) (v : Space 2) (right : Bool) (t : I) :
    assemble right x side (inputRadius B r v) (slot B.p B.f (B.off v)) (slot B.q B.g (B.off v))
      B.dir (-B.dir) t =
    place3 B x side ((if right then Canonical.runRight else Canonical.run) (B.rad r) B.span (B.V v) t) := by
  let ex := quarter x side (inputRadius B r v) (slot B.q B.g (B.off v)) (-B.dir)
  let ex' := Canonical.leave (B.rad r) B.span (B.V v)
  have hm (u : I) :
      Path.segment (x+side*inputRadius B r v, slot B.p B.f (B.off v) + inputRadius B r v • B.dir)
        (x+side*inputRadius B r v, slot B.q B.g (B.off v) + inputRadius B r v • (-B.dir)) u =
      place3 B x side (Canonical.middle (B.rad r) B.span (B.V v) u) := by
    have h₁ := enter_model B x side r v (1:I)
    have h₂ := leave_model B x side r v (1:I)
    simp only [Path.target] at h₁ h₂
    rw [Path.segment_apply, h₁, h₂, place_segment]
    rfl
  have rev : ∀ u, ex.symm u = place3 B x side (ex'.symm u) := fun u ↦ leave_model B x side r v (unitInterval.symm u)
  cases right
  · exact compose_model _ (compose_model _ (enter_model B x side r v) hm) rev t
  · exact compose_model _ (enter_model B x side r v) (compose_model _ hm rev) t

private theorem reverse_assemble (x side r : ℝ) (p q d₁ d₂ : Space 2) (t : I) :
    assemble false x side r p q d₁ d₂ (unitInterval.symm t) = assemble true x side r q p d₂ d₁ t := by
  let en := quarter x side r p d₁
  let ex := quarter x side r q d₂
  let a : Cylinder := (x+side*r,p+r • d₁)
  let b : Cylinder := (x+side*r,q+r • d₂)
  change (((en.trans (Path.segment a b)).trans ex.symm).symm) t =
    (ex.trans ((Path.segment b a).trans en.symm)) t
  rw [Path.trans_symm,Path.trans_symm,Path.symm_symm,Path.segment_symm]

/-- The forward raw path, including its dyadic clock and all parallel tracks. -/
theorem forward_model (B : BendBasis) (P : Port) (plane side r : ℝ) (v : Space 2) (t : I) :
    xyz ((roundBend P plane side r B.p B.q B.f B.g).run (B.off v) t) =
      B.W P plane side r (Canonical.run (B.rad r) B.span (B.V v) t) := by
  let post := fun z : Cylinder ↦ xyz (z.1,P z.2)
  exact congrArg post (assembled_model B (plane-side*r) side r v false t)

/-- Reversing the raw path swaps the two sites and their signed frames.
Its right-associated canonical clock gives the identity at the original time. -/
theorem reverse_model (B : BendBasis) (P : Port) (plane side r : ℝ) (v : Space 2) (t : I) :
    xyz (((roundBend P plane side r B.p B.q B.f B.g).run (B.off v)).symm t) =
      B.reverse.W P plane side r (Canonical.runRight (B.reverse.rad r) B.reverse.span (B.reverse.V v) t) := by
  let post := fun z : Cylinder ↦ xyz (z.1,P z.2)
  have hraw : assemble false (plane-side*r) side (inputRadius B r v) (slot B.p B.f (B.off v))
      (slot B.q B.g (B.off v)) B.dir (-B.dir) (unitInterval.symm t) =
      place3 B.reverse (plane-side*r) side
        (Canonical.runRight (B.reverse.rad r) B.reverse.span (B.reverse.V v) t) := by
    rw [reverse_assemble]
    have hd : B.reverse.dir = -B.dir := B.reversed_dir
    have hr : inputRadius B.reverse r v = inputRadius B r v := by
      change r-⟪signedVec B.g (B.off v),B.reverse.dir⟫ = _
      rw [hd,B.reversed_radial]
    have h := assembled_model B.reverse (plane-side*r) side r v true t
    rw [hr,hd,neg_neg] at h
    exact h
  exact congrArg post hraw

end Shortcut.Tube.BendBasis
