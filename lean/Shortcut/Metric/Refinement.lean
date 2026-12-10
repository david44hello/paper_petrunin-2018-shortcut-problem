/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Extension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Refining a closed time trace subdivides its complementary intervals -/

@[expose] public section
noncomputable section
namespace Shortcut.TimeTrace
open Set MeasureTheory
open scoped ENNReal

def mid {S : Set ℝ} (g : Gap S) := (g.val.1 + g.val.2) / 2

theorem mid_inside {S : Set ℝ} (g : Gap S) : mid g ∈ Ioo g.val.1 g.val.2 := by
  dsimp [mid]; constructor <;> linarith [g.property.2.2.1]

theorem mid_time {S : Set ℝ} (g : Gap S) : mid g ∈ time :=
  ⟨g.property.1.1.trans (mid_inside g).1.le, (mid_inside g).2.le.trans g.property.2.1.2⟩

variable {C D : TimeTrace} (hCD : C.carrier ⊆ D.carrier)

/-- The unique original gap containing a gap of the enlarged trace. -/
def parentGap (g : Gap D.carrier) : Gap C.carrier :=
  C.gapAt (mid_time g) (fun h => Set.disjoint_left.mp g.property.2.2.2.2.2 (mid_inside g) (hCD h))

theorem parentGap_contains (g : Gap D.carrier) :
    (parentGap hCD g).val.1 ≤ g.val.1 ∧ g.val.2 ≤ (parentGap hCD g).val.2 := by
  change C.left (mid g) ≤ g.val.1 ∧ g.val.2 ≤ C.right (mid g)
  have h := mid_inside g
  have L := (C.left_spec (mid_time g)).1
  have R := (C.right_spec (mid_time g)).1
  constructor
  · by_contra! H
    exact Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨H,lt_of_le_of_lt L.2 h.2⟩ (hCD L.1)
  · by_contra! H
    exact Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨lt_of_lt_of_le h.1 R.2,H⟩ (hCD R.1)

/-- The total time length of the pieces of any one original gap is at most
the time length of that gap, including for countably many pieces. -/
theorem total_fiber_length_le (g : Gap C.carrier) :
    (∑' i : (parentGap hCD) ⁻¹' {g}, ENNReal.ofReal (i.val.val.2-i.val.val.1)) ≤
      ENNReal.ofReal (g.val.2-g.val.1) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let I (j : S) := Ioo j.val.val.val.1 j.val.val.val.2
  have disj : Pairwise (fun i j : S => Disjoint (I i) (I j)) := by
    intro i j hij
    exact D.disjoint_gap_interiors (fun h => hij (Subtype.ext (Subtype.ext h)))
  have sub : (⋃ j : S, I j) ⊆ Ioo g.val.1 g.val.2 := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    have h := parentGap_contains hCD j.val.val
    have he : parentGap hCD j.val.val = g := j.val.property
    rw [he] at h
    exact ⟨h.1.trans_lt hj.1,hj.2.trans_le h.2⟩
  have h := measure_mono (μ := volume) sub
  rw [measure_iUnion disj (fun _ => measurableSet_Ioo), tsum_fintype, Real.volume_Ioo] at h
  rw [← Finset.sum_attach]
  simpa only [Finset.attach_eq_univ,I,Real.volume_Ioo] using h

end Shortcut.TimeTrace
