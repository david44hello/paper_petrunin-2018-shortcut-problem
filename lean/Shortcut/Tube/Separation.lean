/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing
public import Shortcut.Tube.TurnProgress
public import Shortcut.Tube.ShortChord

/-! # Separation for the rounded turns in the actual stage substitution -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped RealInnerProductSpace unitInterval

/-- Read the turning parameter after undoing the parent port. The third
(binormal) coordinate is immaterial for this inverse. -/
def bendProgress (P : Port) (plane side rad : ℝ) (p q : Space 2) (z : Cylinder) : ℝ :=
  RoundedTurn.progress rad ‖q-p‖ (side*(z.1-(plane-side*rad)))
    ⟪Function.invFun P z.2 - p, ‖q-p‖⁻¹ • (q-p)⟫

private theorem read_trans {X : Type*} [TopologicalSpace X] {a b c : X} {a' b' c' : ℝ}
    (read : X → ℝ) {A : Path a b} {B : Path b c} {A' : Path a' b'} {B' : Path b' c'}
    (h : ∀ t, read (A t) = A' t) (h' : ∀ t, read (B t) = B' t) :
    ∀ t, read (A.trans B t) = A'.trans B' t := by
  intro t
  simp only [Path.trans_apply]
  split <;> first | exact h _ | exact h' _

/-- All parallel tracks of the implemented bend have the same recoverable
strictly increasing clock. Only positivity of the *offset* radius is required. -/
theorem roundBend_progress (P : Port) (hP : Function.Injective P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad < ‖q-p‖)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) (v : Space 2)
    (hv : ‖v‖ < rad) (t : I) :
    bendProgress P plane side rad p q ((roundBend P plane side rad p q f g).run v t) =
      RoundedTurn.turnClock t := by
  let dir := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*rad
  let r := rad-⟪signedVec f v,dir⟫
  let u := slot p f v
  let w := slot q g v
  let en := quarter x side r u dir
  let ex := quarter x side r w (-dir)
  let mid := Path.segment (x+side*r,u+r • dir) (x+side*r,w+r • (-dir))
  let read := fun z : Cylinder => RoundedTurn.progress rad ‖q-p‖ (side*(z.1-x)) ⟪z.2-p,dir⟫
  have hdir : ‖dir‖ = 1 := by simp [dir,norm_smul, sub_ne_zero.mpr (Ne.symm hpq)]
  have hr : 0 < r := by
    have hh := real_inner_le_norm (signedVec f v) dir
    rw [hdir,mul_one,norm_signedVec] at hh
    dsimp [r]; linarith
  have self : ⟪dir,dir⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hdir,one_pow]
  have hp : ⟪q-p,dir⟫ = ‖q-p‖ := by
    simp [dir,real_inner_smul_right,pow_two,
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))]
  have hg : ⟪signedVec g v,dir⟫ = -⟪signedVec f v,dir⟫ := by
    rw [href,inner_sub_left,real_inner_smul_left,self]; ring
  have hxs (a : ℝ) : side*(x+side*r*a-x) = r*a := by linear_combination r*a*hs
  have hen (a : ℝ) : ⟪u+(r*(1-a)) • dir-p,dir⟫ = rad-r*a := by
    change ⟪p+signedVec f v+(r*(1-a)) • dir-p,dir⟫ = _
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left,self,mul_one]
    dsimp [r]; ring
  have hex (a : ℝ) : ⟪w+(r*(1-a)) • (-dir)-p,dir⟫ = ‖q-p‖-rad+r*a := by
    change ⟪q+signedVec g v+(r*(1-a)) • (-dir)-p,dir⟫ = _
    rw [inner_sub_left] at hp
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left,inner_neg_left,self,hg]
    dsimp [r]; linarith only [hp]
  have hθ (j : I) : 0 ≤ Real.cos ((j:ℝ)*(Real.pi/2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg j.2.1 Real.pi_pos.le, Real.pi_pos],
      by nlinarith [mul_nonneg (sub_nonneg.mpr j.2.2) Real.pi_pos.le]⟩
  have h₁ (j : I) : read (en j) = RoundedTurn.arcClock j := by
    dsimp only [read,en,quarter,Path.coe_mk_mk, RoundedTurn.arcClock]
    rw [hxs,hen]
    exact RoundedTurn.progress_first _ _ hr (hθ j) (Real.sin_sq_add_cos_sq _)
  have h₃ (j : I) : read (ex.symm j) = RoundedTurn.backwardClock.symm j := by
    let a := unitInterval.symm j
    change RoundedTurn.progress _ _ (side*(x+side*r*Real.sin ((a:ℝ)*(Real.pi/2))-x))
      ⟪w+(r*(1-Real.cos ((a:ℝ)*(Real.pi/2)))) • (-dir)-p,dir⟫ = _
    rw [hxs,hex]
    exact RoundedTurn.progress_last hD hr (hθ a) (Real.sin_sq_add_cos_sq _)
  have h₂ (j : I) : read (mid j) = Path.segment (1:ℝ) 2 j := by
    have hA := hen 0
    have hB := hex 0
    simp only [sub_zero,mul_one,mul_zero,add_zero] at hA hB
    rw [inner_sub_left] at hA hB
    simp only [mid,read,Path.segment_apply,AffineMap.lineMap_apply_module,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    change RoundedTurn.progress _ _ (side*((1-(j:ℝ))*(x+side*r)+(j:ℝ)*(x+side*r)-x))
      ⟪(1-(j:ℝ)) • (u+r • dir)+(j:ℝ) • (w+r • (-dir))-p,dir⟫ = (1-(j:ℝ))*1+(j:ℝ)*2
    rw [show side*((1-(j:ℝ))*(x+side*r)+(j:ℝ)*(x+side*r)-x) = r by linear_combination r*hs]
    rw [show ⟪(1-(j:ℝ)) • (u+r • dir)+(j:ℝ) • (w+r • (-dir))-p,dir⟫ =
        rad+(j:ℝ)*(‖q-p‖-2*rad) by
      rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
      linear_combination (1-(j:ℝ))*hA+(j:ℝ)*hB]
    rw [RoundedTurn.progress_middle hD hr j.2]
    ring
  let total := (en.trans mid).trans ex.symm
  change RoundedTurn.progress _ _ (side*((total t).1-x))
      ⟪Function.invFun P (P (total t).2)-p,dir⟫ = _
  rw [Function.leftInverse_invFun hP]
  exact read_trans read (read_trans read h₁ h₂) h₃ t

/-- Each fresh turn has joint time/normal injectivity, even on the open disk of
radius equal to its curvature radius (four times the stage tube radius). -/
theorem roundBend_injective (P : Port) (hP : Isometry P) (plane side rad : ℝ)
    (p q : Space 2) (f g : Signs) (hs : side^2=1) (hpq : p ≠ q) (hD : 2*rad < ‖q-p‖)
    (href : Reflects f g (‖q-p‖⁻¹ • (q-p))) :
    InjOn (fun z : I × Space 2 => (roundBend P plane side rad p q f g).run z.2 z.1)
      (univ ×ˢ Metric.ball 0 rad) := by
  rintro ⟨s,v⟩ hv ⟨t,w⟩ hw he
  have hd : ‖‖q-p‖⁻¹ • (q-p)‖=1 := by simp [norm_smul,sub_ne_zero.mpr (Ne.symm hpq)]
  have hz := congrArg (bendProgress P plane side rad p q) he
  have ht := RoundedTurn.turnClock_strict.injective (by
    simpa only [roundBend_progress P hP.injective plane side rad p q f g hs hpq hD href v
      (by simpa using hv.2) s,roundBend_progress P hP.injective plane side rad p q f g hs hpq hD href w
      (by simpa using hw.2) t] using hz)
  subst t
  exact Prod.ext rfl ((roundBend_iso P hP plane side rad p q f g hs hd href s).injective (congrArg xyz he))

end Shortcut.Tube
