/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.StageFrameCap
public import Shortcut.Tube.WideInjectivity
public import Shortcut.Dimension.AttachmentSetReal
public import Shortcut.Dimension.ExplicitBox
public import Shortcut.Tree.Attachment

/-! # Euclidean conclusions assembled from framed stage paths -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped ENNReal unitInterval

theorem separation_of_framing (g : Regime) (k : ℕ)
    (F : FramedRun (radius g k) (stagePath g k)) : DiskSeparation g k :=
  diskSeparation_of_wide_frame g k F (stage_wide_injective g k)

theorem fixed_all_ambient (D : ∀ k, DiskSeparation .fixed (k+1)) :
    ∃ p ∈ limitSet .fixed, ∃ q ∈ limitSet .fixed, p 0 = 0 ∧ q 0 = 1 ∧
      ENNReal.ofReal (5/1000000000) ≤ shortcutDist (limitSet .fixed) p q ∧
      ∀ k (γ : Curve (zeroPad k p) (zeroPad k q)),
        ENNReal.ofReal (5/1000000000) ≤ outsideLength (zeroPad k '' limitSet .fixed) γ.val := by
  obtain ⟨p,hp,q,hq,l,r,h⟩ := fixed_limit_of_disk_separation D
  have hc : IsClosed (limitSet .fixed) := (explicit_nested_limit .fixed).1.isClosed
  refine ⟨p,hp,q,hq,l,r,h,fun k γ => ?_⟩
  rw [← shortcutDist_zeroPad k hc hp hq] at h
  exact h.trans (iInf_le _ γ)

/-- A left-slab attachment in the higher-dimensional ambient cube preserves
the lower bound, even for a shortcut that moves through the new coordinates. -/
theorem varying_attachment_lower (D : ∀ k, DiskSeparation .varying (k+1))
    (k : ℕ) {p q : Space 3} (hq : q ∈ limitSet .varying) (right : q 0 = 1)
    {A : Set (Space (3+k))} (ha : IsClosed A) (hpA : zeroPad k p ∈ A)
    (haL : ∀ z ∈ A, z ((0 : Fin 3).castAdd k) ≤ 1/20) :
    ENNReal.ofReal (5/2000000000) ≤
      shortcutDist (zeroPad k '' limitSet .varying ∪ A) (zeroPad k p) (zeroPad k q) := by
  let K := limitSet .varying
  let j := zeroPad (m := 3) k
  have hc : IsCompact K := (explicit_nested_limit .varying).1
  have hc' := (hc.image (zeroPad_isometry 3 k).continuous).isClosed
  have qmem : j q ∈ j '' K := mem_image_of_mem j hq
  apply shortcutDist_union_lower hc' ha hpA qmem
  rintro x hx _ ⟨y,hy,rfl⟩ hxy
  have small : dist x (j y) < (5/2000000000 : ℝ) := by
    rw [edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hxy
  have hnear := PiLp.dist_apply_le (j y) x ((0 : Fin 3).castAdd k)
  rw [Real.dist_eq,dist_comm (j y)] at hnear
  have ye : j y ((0 : Fin 3).castAdd k) = y 0 := by simp [j,zeroPad] 
  rw [ye] at hnear
  have cross : Tree.Across (Tree.variableLeft 0) (Tree.variableRight 0) (y 0) (q 0) := by
    left
    rw [right]
    norm_num [Tree.variableLeft,Tree.variableRight,a,b,radius]
    linarith [haL x hx,(abs_le.mp hnear).2]
  rw [← shortcutDist_eq_intrinsicDist hc' (mem_image_of_mem j hy) qmem,shortcutDist_zeroPad k hc.isClosed hy hq]
  exact (Tree.variable_axis_lower_bound_of_cross hc.isClosed hy hq height_lipschitz.continuous.continuousOn cross
    (fun n => axisOfDiskSeparation .varying n (D n))).2

theorem varying_all_dimensions (D : ∀ k, DiskSeparation .varying (k+1)) :
    let K := limitSet .varying
    ∃ p ∈ K, ∃ q ∈ K, p 0 = 0 ∧ q 0 = 1 ∧
      ENNReal.ofReal (5/2000000000) ≤ shortcutDist K p q ∧
      dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2 ∧
      ∀ (k : ℕ) (d : ℝ), 2 ≤ d → d ≤ (3+k : ℕ) →
        ∃ A : Set (Space (3+k)), IsCompact A ∧ IsConnected A ∧
          A ⊆ cube ∧ (∀ z ∈ A, z ((0 : Fin 3).castAdd k) ≤ 1/20) ∧ zeroPad k p ∈ A ∧
          dimH A = ENNReal.ofReal d ∧ IsCompact (zeroPad k '' K ∪ A) ∧ IsConnected (zeroPad k '' K ∪ A) ∧
          zeroPad k '' K ∪ A ⊆ cube ∧ dimH (zeroPad k '' K ∪ A) = ENNReal.ofReal d ∧
          ENNReal.ofReal (5/2000000000) ≤ shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q) := by
  let K := limitSet .varying
  obtain ⟨hc,hn,hcube,_⟩ := explicit_nested_limit .varying
  obtain ⟨p,hp,q,hq,l,r,hcost⟩ := varying_limit_of_disk_separation D
  have pos : 0 < shortcutDist K p q := lt_of_lt_of_le (by norm_num : 0 < ENNReal.ofReal (5/2000000000)) hcost
  obtain ⟨hH,hL,hU⟩ := explicit_limit_dimensions_of_shortcut_pos hp hq pos
  refine ⟨p,hp,q,hq,l,r,hcost,hH,hL,hU,?_⟩
  intro k d hd hn'
  let i := (0 : Fin 3).castAdd k
  let j := zeroPad (m := 3) k
  have hj : Isometry j := zeroPad_isometry 3 k
  have inCube : j '' K ⊆ cube := by
    rintro _ ⟨y,hy,rfl⟩
    exact zeroPad_cube (hcube hy)
  have hpl : j p i = 0 := by simpa [j,zeroPad,i] using l
  have hdim : dimH (j '' K) ≤ ENNReal.ofReal d := by
    rw [hj.dimH_image,show dimH K = 2 from hH]
    exact_mod_cast (show ENNReal.ofReal 2 ≤ ENNReal.ofReal d from ENNReal.ofReal_le_ofReal hd)
  obtain ⟨A,hcA,hnA,hs,hpA,hDA,hcS,hnS,hDS⟩ := Attachment.attachTo i (hc.image hj.continuous)
    (hn.image j hj.continuous.continuousOn) (j p) (mem_image_of_mem j hp)
    (show j p ∈ Attachment.slab i from ⟨inCube (mem_image_of_mem j hp),by rw [hpl]; norm_num⟩)
    (by linarith : 1 ≤ d) hn' hdim
  have hAc : A ⊆ cube := fun z hz => (hs hz).1
  have near : ∀ z ∈ A, z i ≤ 1/20 := fun z hz => (hs hz).2
  exact ⟨A,hcA,hnA,hAc,near,hpA,hDA,hcS,hnS,union_subset inCube hAc,hDS,
    varying_attachment_lower D k hq r hcA.isClosed hpA near⟩

end Shortcut.Tube
