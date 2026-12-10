/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.TurnCoordinates

/-! # Recentering a transported rounded turn around its actual axis -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open scoped RealInnerProductSpace

structure BendBasis where
  p : Space 2
  q : Space 2
  f : Signs
  g : Signs
  off : Port
  off_iso : Isometry off
  distinct : q ≠ p
  reflect : Reflects f g (‖q-p‖⁻¹ • (q-p))

namespace BendBasis
variable (B : BendBasis)

def D := ‖B.q-B.p‖
def dir := B.D⁻¹ • (B.q-B.p)
theorem D_pos : 0 < B.D := norm_pos_iff.mpr (sub_ne_zero.mpr B.distinct)
theorem dir_unit : ‖B.dir‖=1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos B.D_pos]
  change B.D⁻¹*B.D=1
  exact inv_mul_cancel₀ B.D_pos.ne'

def U := along B.dir B.dir_unit
def coord (v : Space 2) := B.U.symm (signedVec B.f (B.off v))
theorem coord_iso : Isometry B.coord := B.U.symm.isometry.comp ((signedVec_isometry B.f).comp B.off_iso)
def o := B.coord 0
def V := linearPart B.coord_iso
def rad (r : ℝ) := r - B.o 0
def span := B.D - 2*B.o 0
def W (P : Port) (plane side r : ℝ) := world P (plane-side*r) side B.p B.U B.o
theorem W_iso (P : Port) (hP : Isometry P) (plane side r : ℝ) (hs : side^2=1) :
    Isometry (B.W P plane side r) := world_isometry P hP _ _ hs _ _ _

theorem entry_coord (v : Space 2) : B.coord v = B.o + B.V v := by
  rw [add_comm]
  exact (linearPart_add_origin B.coord_iso v).symm
theorem entry_vec (v : Space 2) : signedVec B.f (B.off v) = B.U (B.o+B.V v) := by
  rw [← B.entry_coord]
  exact (B.U.apply_symm_apply _).symm
theorem radial (v : Space 2) : ⟪signedVec B.f (B.off v),B.dir⟫ = B.o 0 + (B.V v) 0 := by
  rw [← radial_component B.dir B.dir_unit]
  exact congrArg (fun z : Space 2 => z 0) (B.entry_coord v)
theorem axis_vec : B.U !₂[1,0] = B.dir := along_basis .. 
theorem site_displacement : B.q-B.p = B.D • B.dir := by
  rw [dir,smul_smul,mul_inv_cancel₀ B.D_pos.ne',one_smul]
theorem q_eq : B.q = B.p+B.U !₂[B.D,0] := by
  have h : (!₂[B.D,0] : Space 2) = B.D • (!₂[1,0] : Space 2) := by ext i; fin_cases i <;> simp
  rw [h,map_smul,B.axis_vec,← B.site_displacement]; abel

theorem exit_vec (v : Space 2) :
    signedVec B.g (B.off v) = B.U (!₂[-(B.coord v 0),B.coord v 1]) := by
  rw [B.reflect (B.off v)]
  change signedVec B.f (B.off v) - (2*⟪signedVec B.f (B.off v),B.dir⟫) • B.dir = _
  have rad : ⟪signedVec B.f (B.off v),B.dir⟫ = B.coord v 0 := (radial_component ..).symm
  rw [rad,← B.axis_vec,← map_smul,show signedVec B.f (B.off v) = B.U (B.coord v) from
    (B.U.apply_symm_apply _).symm,← map_sub]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

theorem tight_offset {r s : ℝ} (hs : 0 ≤ s)
    (fits : ∀ v, ‖v‖ ≤ s → ‖B.off v‖ ≤ r) : B.o 0 + s ≤ r := by
  let v := B.V.symm (!₂[s,0])
  have ns : ‖(!₂[s,0] : Space 2)‖ = s := by
    apply (sq_eq_sq₀ (norm_nonneg _) hs).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have hv : ‖v‖ ≤ s := by dsimp [v]; rw [B.V.symm.norm_map,ns]
  have b := fits v hv
  have hnorm : ‖B.coord v‖ = ‖B.off v‖ := (B.U.symm.norm_map _).trans (norm_signedVec ..)
  have coordle := PiLp.norm_apply_le (B.coord v) (0:Fin 2)
  rw [Real.norm_eq_abs,hnorm] at coordle
  have le := (le_abs_self (B.coord v 0)).trans (coordle.trans b)
  rw [B.entry_coord] at le
  simpa [v] using le

theorem radius_room {R s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R)
    (fits : ∀ v, ‖v‖ ≤ 7*s/2 → ‖B.off v‖ ≤ 7*R/2) :
    4*s ≤ B.rad (4*R) := by
  have h := B.tight_offset (show 0 ≤ 7*s/2 by positivity) fits
  dsimp only [rad]
  linarith

theorem span_room {r : ℝ} (h : 2*r < B.D) : 2*B.rad r < B.span := by
  dsimp only [rad,span]; linarith

theorem reversed_dir : ‖B.p-B.q‖⁻¹ • (B.p-B.q) = -B.dir := by
  rw [norm_sub_rev,← neg_sub B.q B.p,smul_neg]; rfl

theorem reversed_radial (v : Space 2) : ⟪signedVec B.g v,-B.dir⟫ = ⟪signedVec B.f v,B.dir⟫ := by
  rw [B.reflect v]
  change ⟪signedVec B.f v - (2*⟪signedVec B.f v,B.dir⟫) • B.dir,-B.dir⟫ = _
  rw [inner_neg_right,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,B.dir_unit]
  ring

def reverse : BendBasis where
  p := B.q
  q := B.p
  f := B.g
  g := B.f
  off := B.off
  off_iso := B.off_iso
  distinct := B.distinct.symm
  reflect := by
    intro v
    rw [B.reversed_dir,B.reversed_radial,B.reflect v]
    change _ = signedVec B.f v - (2*⟪signedVec B.f v,B.dir⟫) • B.dir - (2*⟪signedVec B.f v,B.dir⟫) • (-B.dir)
    simp

theorem reverse_rad (r : ℝ) : B.reverse.rad r = B.rad r := by
  unfold rad
  rw [show B.reverse.o 0 = ⟪signedVec B.g (B.off 0),-B.dir⟫ by
    change (along _ _).symm _ 0 = _; rw [radial_component]; rw [← B.reversed_dir]; rfl,
    B.reversed_radial]
  rw [show B.o 0 = ⟪signedVec B.f (B.off 0),B.dir⟫ from radial_component ..]

theorem reverse_span : B.reverse.span = B.span := by
  have ho : B.reverse.o 0 = B.o 0 := by have := B.reverse_rad 0; simpa [rad] using this
  change ‖B.p-B.q‖-2*B.reverse.o 0 = ‖B.q-B.p‖-2*B.o 0
  rw [ho,norm_sub_rev]

end BendBasis
end Shortcut.Tube
