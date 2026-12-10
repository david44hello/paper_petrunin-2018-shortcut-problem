/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Gaps
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Continuous interpolation on every gap of a closed trace -/

@[expose] public section
noncomputable section

namespace Shortcut.TimeTrace
open Set
variable (C : TimeTrace) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (x y : E) (w : ℝ) : E := (1-w) • x + w • y

def extend (σ : ℝ → E) (t : ℝ) : E :=
  blend (σ (C.left t)) (σ (C.right t)) ((t-C.left t)/(C.right t-C.left t))

theorem extend_eq (σ : ℝ → E) {t : ℝ} (ht : t ∈ C.carrier) : C.extend σ t = σ t := by
  simp [extend, C.left_eq ht, C.right_eq ht, blend]

theorem extend_on_gap (σ : ℝ → E) (g : Gap C.carrier) {t : ℝ} (ht : t ∈ Ioo g.val.1 g.val.2) :
    C.extend σ t = blend (σ g.val.1) (σ g.val.2) ((t-g.val.1)/(g.val.2-g.val.1)) := by
  have h := C.gap_locally_constant g ht
  simp [extend,h.1,h.2]

theorem extend_lerp (σ : ℝ → E) {l r w : ℝ} (hl : l ∈ C.carrier) (hr : r ∈ C.carrier)
    (hlr : l ≤ r) (hg : Disjoint (Ioo l r) C.carrier) (hw : w ∈ time) :
    C.extend σ ((1-w)*l+w*r) = blend (σ l) (σ r) w := by
  by_cases hz : w = 0
  · simp [hz,blend,C.extend_eq σ hl]
  by_cases ho : w = 1
  · simp [ho,blend,C.extend_eq σ hr]
  rcases hlr.eq_or_lt with he | he
  · subst r
    rw [show (1-w)*l+w*l=l by ring, C.extend_eq σ hl]
    rw [blend, ← add_smul]; simp
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hz)
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 ho
  have hin : (1-w)*l+w*r ∈ Ioo l r :=
    ⟨by nlinarith [mul_pos hw0 (sub_pos.mpr he)],
     by nlinarith [mul_pos (sub_pos.mpr hw1) (sub_pos.mpr he)]⟩
  let g : Gap C.carrier := ⟨(l,r), C.subset_time hl,C.subset_time hr,he,Or.inl hl,Or.inl hr,hg⟩
  rw [C.extend_on_gap σ g hin]
  congr 1
  change ((1-w)*l+w*r-l)/(r-l) = w
  field_simp; ring

private abbrev Raw (C : TimeTrace) := C.carrier × C.carrier × time

private def compatible (C : TimeTrace) (d : Raw C) : Prop :=
  d.1.val ≤ d.2.1.val ∧ ∀ x ∈ C.carrier, x ≤ d.1.val ∨ d.2.1.val ≤ x

private lemma compatible_closed : IsClosed {d : Raw C | compatible C d} := by
  have hl : Continuous (fun d : Raw C => d.1.val) := continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun d : Raw C => d.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  refine (isClosed_le hl hr).inter ?_
  change IsClosed {d : Raw C | ∀ x ∈ C.carrier, x ≤ d.1.val ∨ d.2.1.val ≤ x}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (isClosed_le continuous_const hl).union (isClosed_le hr continuous_const)

/-- Compact endpoint pairs with no trace point strictly between them map
onto the time interval. Interpolation is continuous on that compact parameter
space and agrees at all points of each fiber. -/
theorem continuousOn_extend {σ : ℝ → E} (hσ : ContinuousOn σ C.carrier) :
    ContinuousOn (C.extend σ) time := by
  let _ : CompactSpace C.carrier :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset C.closed C.subset_time)
  let _ : CompactSpace time := isCompact_iff_compactSpace.mp isCompact_Icc
  let D := {d : Raw C // compatible C d}
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (C.compatible_closed.isCompact)
  let l (d : D) := d.val.1
  let r (d : D) := d.val.2.1
  let w (d : D) := d.val.2.2
  have lc : Continuous l := continuous_fst.comp continuous_subtype_val
  have rc : Continuous r := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have wc : Continuous w := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  let pos (d : D) : time :=
    ⟨(1-(w d).val)*(l d).val+(w d).val*(r d).val, by
      have L := C.subset_time (l d).property
      have R := C.subset_time (r d).property
      have W := (w d).property
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr W.2) L.1) (mul_nonneg W.1 R.1),?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr W.2) (sub_nonneg.mpr L.2),
        mul_nonneg W.1 (sub_nonneg.mpr R.2)]⟩
  have pc : Continuous pos := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp wc)).mul
      (continuous_subtype_val.comp lc)).add
      ((continuous_subtype_val.comp wc).mul (continuous_subtype_val.comp rc))
  have onto : Function.Surjective pos := by
    rintro ⟨t, ht⟩
    by_cases hmem : t ∈ C.carrier
    · refine ⟨⟨(⟨t,hmem⟩, ⟨t,hmem⟩, ⟨0, le_rfl, zero_le_one⟩), le_rfl, fun x _ => le_total x t⟩,?_⟩
      apply Subtype.ext
      change (1-(0:ℝ))*t+0*t=t
      ring
    · let L := C.left t
      let R := C.right t
      have ⟨hl,hr⟩ := C.in_open_gap ht hmem
      have hLR : 0 < R-L := sub_pos.mpr (hl.trans hr)
      let W := (t-L)/(R-L)
      have hW : W ∈ time := ⟨div_nonneg (sub_nonneg.mpr hl.le) hLR.le,
        (div_le_one hLR).mpr (sub_le_sub_right hr.le _)⟩
      refine ⟨⟨(⟨L,(C.left_spec ht).1.1⟩, ⟨R,(C.right_spec ht).1.1⟩, ⟨W,hW⟩),
        (hl.trans hr).le, ?_⟩,?_⟩
      · intro x hx
        by_contra! h
        exact Set.disjoint_left.mp (C.no_trace_between ht) h hx
      · apply Subtype.ext
        change (1-W)*L+W*R=t
        dsimp [W]
        field_simp [hLR.ne']; ring
  rw [continuousOn_iff_continuous_domRestrict]
  apply (pc.isClosedMap.isQuotientMap pc onto).continuous_iff.mpr
  have sc := continuousOn_iff_continuous_domRestrict.mp hσ
  have hmix : Continuous (fun d : D => blend (σ (l d)) (σ (r d)) (w d)) :=
    ((continuous_const.sub (continuous_subtype_val.comp wc)).smul (sc.comp lc)).add
      ((continuous_subtype_val.comp wc).smul (sc.comp rc))
  apply hmix.congr
  intro d
  symm
  apply C.extend_lerp σ (l d).property (r d).property d.property.1 _ (w d).property
  apply Set.disjoint_left.mpr
  intro x hx hxC
  exact (d.property.2 x hxC).elim hx.1.not_ge hx.2.not_ge

end Shortcut.TimeTrace
