/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Box
public import Shortcut.Dimension.Nested
public import Shortcut.Tube.Bishop
public import Shortcut.Tube.Parameters

/-! # Applying the dimension estimates to images of Bishop normal disks -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Metric

theorem stageScale_eq_radius (k : ℕ) : stageScale k = Tube.radius .varying k := by
  induction k with
  | zero => exact stageScale_zero
  | succ k ih => simp [stageScale_succ, Tube.radius, Tube.zoom, ih]

theorem stageMultiplicity_eq (k : ℕ) : stageMultiplicity (k+1) = Tube.multiplicity .varying k := rfl

/-- Length bookkeeping for one replacement. The indices label the parent's
pieces and the crossings that support transverse turns. Each strand slot and
turn slot records the length actually used (zero for an unused slot). -/
theorem varying_stage_length {ι κ : Type*} [Fintype ι] [Fintype κ] (k : ℕ)
    (piece : ι → ℝ) (crossing : κ → ℝ) (L : ℝ)
    (strand : ι → Fin (3*(2*Tube.multiplicity .varying k+1)) → ℝ)
    (turn : κ → Fin (6*(2*Tube.multiplicity .varying k+1)) → ℝ)
    (hL : 0 ≤ L) (hp : ∑ i, piece i ≤ L)
    (hc : ∑ i, crossing i ≤ L) (hcmin : ∀ i, 3/10 ≤ crossing i)
    (hs : ∀ i j, strand i j ≤ 5/4 * piece i)
    (ht : ∀ i j, turn i j ≤ 50 * Tube.radius .varying (k+1)) :
    (∑ i, ∑ j, strand i j) + (∑ i, ∑ j, turn i j) ≤ 10 * Tube.multiplicity .varying k * L := by
  let M : ℝ := Tube.multiplicity .varying k
  have hM : 10 ≤ M := by
    dsimp [M, Tube.multiplicity]
    exact_mod_cast (show 10 ≤ 600000 * 2^(k+1) by
      have := Nat.one_le_two_pow (n := k+1)
      omega)
  have hR : Tube.radius .varying (k+1) ≤ 1/10000 := by
    rw [← stageScale_eq_radius, ← stageScale_zero]
    exact stageScale_antitone (Nat.zero_le _)
  have hc' := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hcmin i).trans hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc'
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hs i j
  have ht' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => (ht i j).trans
      (mul_le_mul_of_nonneg_left hR (by norm_num))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← Finset.mul_sum] at hs' ht'
  change _ ≤ 10 * M * L
  change _ ≤ (3*(2*M+1)) * _ at hs'
  change _ ≤ (Fintype.card κ : ℝ) * ((6*(2*M+1)) * (50*(1/10000))) at ht'
  have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (3*(2*M+1))*(5/4) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc' (show 0 ≤ (2*M+1)/10 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hM hL]

namespace BishopFrame
variable {L R : ℝ} (F : BishopFrame L R)

/-- The actual image of the closed parameter cylinder, with flat end disks. -/
def closedTube : Set (Space 3) :=
  (fun z : ℝ × Space 2 => F.tubeMap z.1 z.2) '' (Icc 0 L ×ˢ closedBall 0 R)

theorem center_lipschitzOn : LipschitzOnWith 1 F.center (Icc 0 L) := by
  apply (convex_Icc 0 L).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (F.center_deriv s hs).hasDerivWithinAt)
  intro s hs
  exact_mod_cast (F.unit s hs).le

private theorem joint_cont : ContinuousOn (fun z : ℝ × Space 2 => F.tubeMap z.1 z.2)
    (Icc 0 L ×ˢ closedBall 0 R) := by
  apply (F.center_lipschitzOn.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)).add
  exact (F.normal_cont.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
    continuous_snd.continuousOn

theorem closedTube_compact : IsCompact F.closedTube :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn F.joint_cont

theorem closedTube_connected (hL : 0 ≤ L) (hR : 0 ≤ R) : IsConnected F.closedTube :=
  ((isConnected_Icc hL).prod (show IsConnected (closedBall (0 : Space 2) R) from
    ⟨⟨0,mem_closedBall_self hR⟩,(convex_closedBall _ _).isPreconnected⟩)).image _ F.joint_cont

theorem closedTube_near {x : Space 3} (hx : x ∈ F.closedTube) :
    ∃ t ∈ Icc 0 L, dist x (F.center t) ≤ R := by
  obtain ⟨⟨s,v⟩,⟨hs,hv⟩,rfl⟩ := hx
  exact ⟨s,hs,by simpa [tubeMap, dist_eq_norm, F.isometry s hs] using
    (show ‖v‖ ≤ R by simpa using hv)⟩

end BishopFrame

/-- For nested face-to-face images of genuine Bishop cylinders, the length
recurrence suffices to bound all three dimensions of their exact intersection. -/
theorem varying_tube_limit (L : ℕ → ℝ)
    (F : ∀ k, BishopFrame (L k) (Tube.radius .varying k))
    (hpos : ∀ k, 0 ≤ L k) (h0 : L 0 ≤ 1)
    (hlen : ∀ k, L (k+1) ≤ 10 * Tube.multiplicity .varying k * L k)
    (hn : ∀ k, (F (k+1)).closedTube ⊆ (F k).closedTube)
    (hcube : (F 0).closedTube ⊆ cube)
    (hl : ∀ k, (F k).center 0 0 = 0) (hr : ∀ k, (F k).center (L k) 0 = 1) :
    let K := ⋂ k, (F k).closedTube
    IsCompact K ∧ IsConnected K ∧ K ⊆ cube ∧ (∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1) ∧
    dimH K ≤ 2 ∧ lowerBoxDim K ≤ 2 ∧ upperBoxDim K ≤ 2 := by
  have hcenter (k) (s : ℝ) (hs : s ∈ Icc 0 (L k)) : (F k).center s ∈ (F k).closedTube :=
    ⟨(s,0), ⟨hs,mem_closedBall_self (Tube.radius_pos ..).le⟩, by simp [BishopFrame.tubeMap]⟩
  obtain ⟨ha,hb,hc,hd⟩ := nested_cube_faces 0 _ (fun k => (F k).closedTube_compact) hn
    (fun k => (F k).closedTube_connected (hpos k) (Tube.radius_pos ..).le) hcube
    (fun k => ⟨_,hcenter k 0 ⟨le_rfl,hpos k⟩,hl k⟩)
    (fun k => ⟨_,hcenter k (L k) ⟨hpos k,le_rfl⟩,hr k⟩)
  refine ⟨ha,hb,hc,hd,tube_dimensions_le_two _ L (fun k => (F k).center) h0 hpos hlen
    (fun k => (F k).center_lipschitzOn) ?_⟩
  intro k x hx
  rw [stageScale_eq_radius]
  exact (F k).closedTube_near (iInter_subset _ k hx)

end Shortcut
