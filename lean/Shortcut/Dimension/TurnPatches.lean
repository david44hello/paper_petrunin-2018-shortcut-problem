/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing
public import Shortcut.Dimension.ChartModel

/-! # Uniform Lipschitz charts for every rounded turn -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube.Chart
open Set Metric
open scoped unitInterval NNReal

private theorem place_lip (P : Port) (hP : LipschitzWith 1 P) :
    LipschitzWith 1 (fun z : Cylinder => (z.1,P z.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [Prod.dist_eq, NNReal.coe_one,one_mul] using
    max_le_max (le_refl (dist z.1 w.1)) (by simpa using hP.dist_le_mul z.2 w.2)

theorem round_charts (P : Port) (hP : LipschitzWith 1 P)
    (plane side s : ℝ) (p q : Space 2) (f g : Signs) (hs : 0 ≤ s) (hsmall : s ≤ 1)
    (hplane : |plane| ≤ 1) (hside : |side| ≤ 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    charts s chartBound 3 (fun v => range ((roundBend P plane side (4*s) p q f g).run v)) := by
  let dir := ‖q-p‖⁻¹ • (q-p)
  let x := plane-side*(4*s)
  have hx : |x| ≤ 10 := by
    dsimp [x]
    have ha := abs_sub plane (side*(4*s))
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 4*s)] at ha
    nlinarith [mul_le_mul_of_nonneg_right hside (show 0 ≤ 4*s by linarith)]
  have hd : ‖dir‖ ≤ 1 := by
    by_cases h : q-p = 0
    · simp [dir,h]
    · simp [dir,norm_smul,h]
  let A := params x side (4*s) p q dir (signedVec f) (signedVec g)
  let place (z : Cylinder) : Cylinder := (z.1,P z.2)
  let patch (i : Fin 3) : Patch := place ∘ model i ∘ A
  have hm : MapsTo A (closedBall 0 s ×ˢ univ) (closedBall 0 10) := by
    intro z hz
    have hv : ‖z.1‖ ≤ s := by simpa using hz.1
    have ht := z.2.property
    simp only [mem_closedBall_zero_iff, A,params,Prod.norm_def, max_le_iff,Real.norm_eq_abs,
      norm_signedVec]
    refine ⟨hx,by linarith,by rw [abs_of_nonneg (by linarith)]; linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith,?_⟩
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  refine ⟨List.ofFn patch,by simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    simpa [patch] using (place_lip P hP).comp_lipschitzOnWith
      ((model_lip i).comp (params_lip _ _ _ _ _ _ _ _ (signedVec_isometry f) (signedVec_isometry g)).lipschitzOnWith hm)
  · rintro v _ ⟨t,rfl⟩
    let r := 4*s - inner ℝ (signedVec f v) dir
    let u := slot p f v
    let w := slot q g v
    let enter := quarter x side r u dir
    let leave := quarter x side r w (-dir)
    let middle := Path.segment (x+side*r,u+r • dir) (x+side*r,w+r • (-dir))
    have h : ((enter.trans middle).trans leave.symm) t ∈ range enter ∪ range middle ∪ range leave := by
      rw [← Path.symm_range leave, ← Path.trans_range, ← Path.trans_range]
      exact mem_range_self t
    rcases h with ((⟨t',ht⟩|⟨t',ht⟩)|⟨t',ht⟩)
    · exact mem_iUnion₂.mpr ⟨patch 0,List.mem_ofFn.mpr ⟨0,rfl⟩,t',congrArg place ht⟩
    · exact mem_iUnion₂.mpr ⟨patch 1,List.mem_ofFn.mpr ⟨1,rfl⟩,t',congrArg place ht⟩
    · exact mem_iUnion₂.mpr ⟨patch 2,List.mem_ofFn.mpr ⟨2,rfl⟩,t',congrArg place ht⟩

end Shortcut.Tube.Chart
