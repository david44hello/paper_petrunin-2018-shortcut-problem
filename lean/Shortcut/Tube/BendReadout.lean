/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Separation
public import Shortcut.Tube.TurnClearance

/-! # Normal-coordinate recovery on a routed bend, at unrelated times -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped RealInnerProductSpace unitInterval

private def perp (e : Space 2) : Space 2 := !₂[-e 1,e 0]

private lemma perp_orth (e : Space 2) : ⟪e,perp e⟫ = 0 := by
  simp [perp,PiLp.inner_apply,Fin.sum_univ_two]; ring

private lemma parseval_plane {e : Space 2} (he : ‖e‖=1) (v : Space 2) :
    ⟪v,e⟫^2 + ⟪v,perp e⟫^2 = ‖v‖^2 := by
  have hh : e 0^2+e 1^2=1 := calc
    _ = ‖e‖^2 := by rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    _ = _ := by rw [he,one_pow]
  simp [perp,PiLp.inner_apply,Fin.sum_univ_two,EuclideanSpace.real_norm_sq_eq]
  linear_combination (v 0^2+v 1^2)*hh

private def view (x side : ℝ) (p e : Space 2) (z : Cylinder) : Space 3 :=
  !₂[side*(z.1-x),⟪z.2-p,e⟫,⟪z.2-p,perp e⟫]

private lemma view_distance (x side : ℝ) (hs : side^2=1) (p e : Space 2) (he : ‖e‖=1)
    (P : Port) (hP : Isometry P) (a b : Cylinder) :
    dist (view x side p e a) (view x side p e b) = dist (xyz (a.1,P a.2)) (xyz (b.1,P b.2)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hh := parseval_plane he (a.2-b.2)
  have hpt := congrArg (·^2) (hP.dist_eq a.2 b.2)
  simp only [dist_eq_norm] at hpt
  rw [inner_sub_left,inner_sub_left] at hh
  simp only [view,xyz,EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Real.dist_eq,
    Matrix.cons_val_zero,Matrix.cons_val_succ,sq_abs]
  simp only [inner_sub_left,sub_sub_sub_cancel_right]
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply] at hpt hh
  linear_combination ((a.1-b.1)^2)*hs + hh - hpt

private def unplace (P : Port) (z : Cylinder) : Cylinder := (z.1,Function.invFun P z.2)

private lemma read_all {X : Type*} [TopologicalSpace X] {a b c : X} {p : Path a b} {q : Path b c}
    {f : X → Prop} (hp : ∀ t, f (p t)) (hq : ∀ t, f (q t)) : ∀ t, f (p.trans q t) := by
  intro t
  simp only [Path.trans_apply]
  split <;> first | exact hp _ | exact hq _

/-- The transverse readout of the point, expressed before the placed parent port. -/
private def decode (P : Port) (plane side rad : ℝ) (p q : Space 2) (z : Cylinder) :=
  RoundedTurn.transverseRead rad ‖q-p‖
    (view (plane-side*rad) side p (‖q-p‖⁻¹ • (q-p)) (unplace P z))

private def offsetVector (e : Space 2) (f : Signs) (v : Space 2) : Space 2 :=
  !₂[-⟪signedVec f v,e⟫,⟪signedVec f v,perp e⟫]

private lemma offsetVector_isometry {e : Space 2} (he : ‖e‖=1) (f : Signs) :
    Isometry (offsetVector e f) := by
  apply Isometry.of_dist_eq
  intro v w
  rw [← (signedVec_isometry f).dist_eq v w]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hh := parseval_plane he (signedVec f v - signedVec f w)
  rw [inner_sub_left,inner_sub_left] at hh
  rw [dist_eq_norm, dist_eq_norm,EuclideanSpace.real_norm_sq_eq (offsetVector e f v - offsetVector e f w),
    Fin.sum_univ_two]
  change (-⟪signedVec f v,e⟫ - -⟪signedVec f w,e⟫)^2 +
    (⟪signedVec f v,perp e⟫-⟪signedVec f w,perp e⟫)^2 = _
  nlinarith only [hh]

private theorem decode_run (P : Port) (hP : Function.Injective P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad < ‖q-p‖)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) (v : Space 2) (hv : ‖v‖ < rad) (t : I) :
    decode P plane side rad p q ((roundBend P plane side rad p q f g).run v t) =
      offsetVector (‖q-p‖⁻¹ • (q-p)) f v := by
  let e := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let a := ⟪signedVec f v,e⟫
  let z := ⟪signedVec f v,perp e⟫
  let r := rad-a
  let u := slot p f v
  let w := slot q g v
  let en := quarter x side r u e
  let ex := quarter x side r w (-e)
  let mid := Path.segment (x+side*r,u+r • e) (x+side*r,w+r • (-e))
  let read := fun c : Cylinder => RoundedTurn.transverseRead rad ‖q-p‖ (view x side p e c)
  have he : ‖e‖=1 := by simp [e,norm_smul,sub_ne_zero.mpr (Ne.symm hpq)]
  have hself : ⟪e,e⟫=1 := by simp [he]
  have hpr : 0 < r := by
    have h := real_inner_le_norm (signedVec f v) e
    rw [norm_signedVec,he,mul_one] at h
    dsimp [r,a]; linarith
  have hΔ : q-p = ‖q-p‖ • e := by simp [e,smul_smul,norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))]
  have hp₁ : ⟪q,e⟫-⟪p,e⟫=‖q-p‖ := by rw [← inner_sub_left,hΔ,real_inner_smul_left,hself,mul_one]; simp [norm_smul,he]
  have hp₂ : ⟪q,perp e⟫-⟪p,perp e⟫=0 := by rw [← inner_sub_left,hΔ,real_inner_smul_left,perp_orth,mul_zero]
  have hg₁ : ⟪signedVec g v,e⟫ = -a := by rw [href,inner_sub_left,real_inner_smul_left,hself]; dsimp [a]; ring
  have hg₂ : ⟪signedVec g v,perp e⟫ = z := by rw [href,inner_sub_left,real_inner_smul_left,perp_orth,mul_zero,sub_zero]
  have beginAlong (b : ℝ) : ⟪u + b • e - p,e⟫ = a+b := by
    simp [u,slot,a,inner_sub_left,inner_add_left,real_inner_smul_left,he]; ring
  have endAlong (b : ℝ) : ⟪w + b • (-e) - p,e⟫ = ‖q-p‖-a-b := by
    simp only [w,slot,ContinuousMap.coe_mk,inner_sub_left,inner_add_left,real_inner_smul_left,inner_neg_left,hself,hg₁]
    linarith only [hp₁]
  have beginAcross (b : ℝ) : ⟪u + b • e - p,perp e⟫ = z := by
    simp [u,slot,z,inner_sub_left,inner_add_left,real_inner_smul_left,perp_orth]
  have endAcross (b : ℝ) : ⟪w + b • (-e) - p,perp e⟫ = z := by
    simp only [w,slot,ContinuousMap.coe_mk,inner_sub_left,inner_add_left,real_inner_smul_left,inner_neg_left,perp_orth,hg₂]
    linarith only [hp₂]
  have hsin (j : I) : 0 ≤ Real.sin ((j:ℝ)*(Real.pi/2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg j.2.1 Real.pi_div_two_pos.le)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr j.2.2) Real.pi_pos.le,Real.pi_pos])
  have hcos (j : I) : 0 ≤ Real.cos ((j:ℝ)*(Real.pi/2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg j.2.1 Real.pi_pos.le,Real.pi_pos],
      by nlinarith [mul_nonneg (sub_nonneg.mpr j.2.2) Real.pi_pos.le]⟩
  have hxs (b : ℝ) : side*(x+side*r*b-x) = r*b := by linear_combination r*b*hs
  have h₁ (j : I) : read (en j) = !₂[-a,z] := by
    let θ := (j:ℝ)*(Real.pi/2)
    change RoundedTurn.transverseRead rad ‖q-p‖ !₂[side*(x+side*r*Real.sin θ-x),
      ⟪u+(r*(1-Real.cos θ)) • e-p,e⟫, ⟪u+(r*(1-Real.cos θ)) • e-p,perp e⟫] = _
    rw [hxs,beginAlong,beginAcross,show a+r*(1-Real.cos θ)=rad-r*Real.cos θ by dsimp [r]; ring,
      RoundedTurn.transverseRead_first hD.le hpr.le (hsin j) (hcos j) (Real.sin_sq_add_cos_sq θ)]
    simp [r]
  have h₃ (j : I) : read (ex.symm j) = !₂[-a,z] := by
    let i := unitInterval.symm j
    let θ := (i:ℝ)*(Real.pi/2)
    change RoundedTurn.transverseRead rad ‖q-p‖ !₂[side*(x+side*r*Real.sin θ-x),
      ⟪w+(r*(1-Real.cos θ)) • (-e)-p,e⟫, ⟪w+(r*(1-Real.cos θ)) • (-e)-p,perp e⟫] = _
    rw [hxs,endAlong,endAcross,show ‖q-p‖-a-r*(1-Real.cos θ)=‖q-p‖-rad+r*Real.cos θ by dsimp [r]; ring,
      RoundedTurn.transverseRead_last hD.le hpr.le (hsin i) (hcos i) (Real.sin_sq_add_cos_sq θ)]
    simp [r]
  have h₂ (j : I) : read (mid j) = !₂[-a,z] := by
    let y := (1-(j:ℝ)) • (u+r • e) + (j:ℝ) • (w+r • (-e))
    have hE := beginAlong r
    have hF := endAlong r
    have hE' := beginAcross r
    have hF' := endAcross r
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left] at hE hF hE' hF'
    have hy : ⟪y-p,e⟫ = rad+(j:ℝ)*(‖q-p‖-2*rad) := by
      simp only [y,inner_sub_left,inner_add_left,real_inner_smul_left]
      dsimp [r] at hE hF ⊢
      linear_combination (1-(j:ℝ))*hE + (j:ℝ)*hF
    have hz : ⟪y-p,perp e⟫=z := by
      simp only [y,inner_sub_left,inner_add_left,real_inner_smul_left]
      linear_combination (1-(j:ℝ))*hE' + (j:ℝ)*hF'
    simp only [read,view,mid,Path.segment_apply,AffineMap.lineMap_apply_module,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    change RoundedTurn.transverseRead rad ‖q-p‖ !₂[side*((1-(j:ℝ))*(x+side*r)+(j:ℝ)*(x+side*r)-x),
      ⟪y-p,e⟫,⟪y-p,perp e⟫] = _
    rw [show side*((1-(j:ℝ))*(x+side*r)+(j:ℝ)*(x+side*r)-x)=r by linear_combination r*hs,hy,hz]
    have hy' : rad+(j:ℝ)*(‖q-p‖-2*rad) ∈ Icc rad (‖q-p‖-rad) := by
      constructor <;> nlinarith [mul_nonneg j.2.1 (sub_nonneg.mpr hD.le),
        mul_nonneg (sub_nonneg.mpr j.2.2) (sub_nonneg.mpr hD.le)]
    rw [RoundedTurn.transverseRead_middle hpr.le hy']
    simp [r]
  let total := (en.trans mid).trans ex.symm
  change RoundedTurn.transverseRead rad ‖q-p‖
    (view x side p e ((total t).1,Function.invFun P (P (total t).2))) = _
  rw [Function.leftInverse_invFun hP]
  exact read_all (f:=fun w => read w = !₂[-a,z]) (read_all (f:=fun w => read w = !₂[-a,z]) h₁ h₂) h₃ t

/-- Different offset labels on the same inherited turn are separated at *all
pairs of times*, even when the points lie on different arcs or on the plateau. -/
theorem roundBend_cross_time_gap (P : Port) (hP : Isometry P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad < ‖q-p‖)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) {v w : Space 2} (hv : ‖v‖ < rad) (hw : ‖w‖ < rad)
    (t u : I) :
    dist v w ≤ dist (xyz ((roundBend P plane side rad p q f g).run v t))
      (xyz ((roundBend P plane side rad p q f g).run w u)) := by
  let turn := roundBend P plane side rad p q f g
  let dir := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  have hdir : ‖dir‖=1 := by simp [dir,norm_smul,sub_ne_zero.mpr (Ne.symm hpq)]
  let X := turn.run v t
  let Y := turn.run w u
  have hrange (v : Space 2) (t : I) : (turn.run v t).2 ∈ range P := ⟨_,rfl⟩
  have hu₁ : P ((unplace P X).2) = X.2 := Function.invFun_eq (hrange v t)
  have hu₂ : P ((unplace P Y).2) = Y.2 := Function.invFun_eq (hrange w u)
  rw [← (offsetVector_isometry hdir f).dist_eq v w,← decode_run P hP.injective plane side rad p q f g hs hpq hD href v hv t,
    ← decode_run P hP.injective plane side rad p q f g hs hpq hD href w hw u]
  apply (RoundedTurn.transverseRead_nonexpansive ..).trans
  change dist (view x side p dir (unplace P X)) (view x side p dir (unplace P Y)) ≤ dist (xyz X) (xyz Y)
  apply le_of_eq
  rw [view_distance x side hs p dir hdir P hP,hu₁,hu₂]
  rfl

/-- Two different inherited copies of the same birth turn retain the clearance
of their entry ports. This compares entire bent paths at unrelated times, using
the real pulls from the constructor. -/
theorem parallel_turn_port_gap (P : Port) (hP : Isometry P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad < ‖q-p‖)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) (U V : Port) (hU : Isometry U) (hV : Isometry V)
    (v w : Space 2) (hv : ‖U v‖ < rad) (hw : ‖V w‖ < rad) (t u : I) :
    let turn := roundBend P plane side rad p q f g
    dist (P (slot p f (U 0))) (P (slot p f (V 0))) - ‖v‖ - ‖w‖ ≤
      dist (xyz ((turn.pull U).run v t)) (xyz ((turn.pull V).run w u)) := by
  intro turn
  rw [hP.dist_eq,(slot_isometry p f).dist_eq]
  have h := dist_triangle4 (U 0) (U v) (V w) (V 0)
  rw [hU.dist_eq,hV.dist_eq,dist_zero_left,dist_zero_right] at h
  exact (by linarith : dist (U 0) (V 0) - ‖v‖ - ‖w‖ ≤ dist (U v) (V w)).trans
    (roundBend_cross_time_gap P hP plane side rad p q f g hs hpq hD href hv hw t u)

end Shortcut.Tube
