/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Threshold

/-! # Finite ordered time intervals labelled by compact subcontinua -/

@[expose] public section
noncomputable section
namespace Shortcut.Banakh
open Set Metric
variable {X : Type*} [MetricSpace X]

/-- The endpoints of a labelled interval carry distinguished values that all
later subdivisions preserve. -/
structure Cell (X : Type*) [MetricSpace X] where
  first : ℝ × X
  last : ℝ × X
  lt_time : first.1 < last.1
  carrier : Set X
  compact : IsCompact carrier
  connected : IsConnected carrier
  start_mem : first.2 ∈ carrier
  end_mem : last.2 ∈ carrier

inductive Partition (X : Type*) [MetricSpace X] where
  | one (c : Cell X)
  | join (left right : Partition X)

namespace Partition

def first : Partition X → ℝ × X
  | .one c => c.first
  | .join a _ => a.first

def last : Partition X → ℝ × X
  | .one c => c.last
  | .join _ b => b.last

def graph : Partition X → Set (ℝ × X)
  | .one c => Icc c.first.1 c.last.1 ×ˢ c.carrier
  | .join a b => a.graph ∪ b.graph

def pins : Partition X → Set (ℝ × X)
  | .one c => {c.first,c.last}
  | .join a b => a.pins ∪ b.pins

def mesh (e : ℝ) : Partition X → Prop
  | .one c => diam c.carrier ≤ e
  | .join a b => a.mesh e ∧ b.mesh e

/-- The time spent in each separating gap pays for the distance between its
marked endpoint values at speed B. -/
def valid (B : ℝ) : Partition X → Prop
  | .one _ => True
  | .join a b => a.valid B ∧ b.valid B ∧ a.last.1 < b.first.1 ∧
      dist a.last.2 b.first.2 ≤ B*(b.first.1-a.last.1)

theorem compact_graph (P : Partition X) : IsCompact P.graph := by
  induction P with
  | one c => exact isCompact_Icc.prod c.compact
  | join a b ha hb => exact ha.union hb

theorem first_pin (P : Partition X) : P.first ∈ P.pins := by
  induction P with
  | one c => exact Or.inl rfl
  | join a b ha _ => exact Or.inl ha

theorem last_pin (P : Partition X) : P.last ∈ P.pins := by
  induction P with
  | one c => exact Or.inr rfl
  | join a b _ hb => exact Or.inr hb

theorem pins_in_graph (P : Partition X) : P.pins ⊆ P.graph := by
  induction P with
  | one c =>
    rintro z (rfl|h)
    · exact ⟨left_mem_Icc.mpr c.lt_time.le,c.start_mem⟩
    · have : z = c.last := h
      exact this ▸ (show c.last ∈ (one c).graph from ⟨right_mem_Icc.mpr c.lt_time.le,c.end_mem⟩)
  | join a b ha hb => exact union_subset_union ha hb

theorem duration {P : Partition X} {B : ℝ} (h : P.valid B) : P.first.1 < P.last.1 := by
  induction P with
  | one c => exact c.lt_time
  | join a b ha hb => exact (ha h.1).trans (h.2.2.1.trans (hb h.2.1))

theorem times {P : Partition X} {B : ℝ} (h : P.valid B) {z : ℝ × X} (hz : z ∈ P.graph) :
    z.1 ∈ Icc P.first.1 P.last.1 := by
  induction P with
  | one c => exact hz.1
  | join a b ha hb =>
    rcases hz with hz|hz
    · obtain ⟨hh,hh'⟩ := ha h.1 hz
      exact ⟨hh,hh'.trans (h.2.2.1.trans (duration h.2.1)).le⟩
    · obtain ⟨hh,hh'⟩ := hb h.2.1 hz
      exact ⟨((duration h.1).trans h.2.2.1).le.trans hh,hh'⟩

theorem fiber_dist {P : Partition X} {B e : ℝ} (h : P.valid B) (hm : P.mesh e)
    {z w : ℝ × X} (hz : z ∈ P.graph) (hw : w ∈ P.graph) (ht : z.1 = w.1) :
    dist z.2 w.2 ≤ e := by
  induction P with
  | one c => exact (dist_le_diam_of_mem c.compact.isBounded hz.2 hw.2).trans hm
  | join a b ha hb =>
    rcases hz with hz|hz <;> rcases hw with hw|hw
    · exact ha h.1 hm.1 hz hw
    · exact False.elim (h.2.2.1.not_ge ((times h.2.1 hw).1.trans (ht ▸ (times h.1 hz).2)))
    · exact False.elim (h.2.2.1.not_ge ((times h.2.1 hz).1.trans (ht.symm ▸ (times h.1 hw).2)))
    · exact hb h.2.1 hm.2 hz hw

/-- If no marked endpoint intervenes, two times lie in a single small
continuum or at the two ends of a paid gap. -/
theorem gap_dist {P : Partition X} {B e : ℝ} (h : P.valid B) (hm : P.mesh e)
    (hB : 0 ≤ B) (he : 0 ≤ e) {z w : ℝ × X} (hz : z ∈ P.graph) (hw : w ∈ P.graph)
    (ht : z.1 ≤ w.1) (gap : ∀ u ∈ P.pins, u.1 ∉ Ioo z.1 w.1) :
    dist z.2 w.2 ≤ 2*e + B*(w.1-z.1) := by
  induction P with
  | one c =>
    have hb := (dist_le_diam_of_mem c.compact.isBounded hz.2 hw.2).trans hm
    linarith [mul_nonneg hB (sub_nonneg.mpr ht)]
  | join a b ha hb =>
    rcases hz with hz|hz <;> rcases hw with hw|hw
    · exact ha h.1 hm.1 hz hw (fun u hu => gap u (Or.inl hu))
    · have hl := (times h.1 hz).2
      have hr := (times h.2.1 hw).1
      have hd := h.2.2.1
      have el : z.1 = a.last.1 := hl.eq_of_not_lt (fun e =>
        gap _ (Or.inl a.last_pin) ⟨e, hd.trans_le hr⟩)
      have er : b.first.1 = w.1 := hr.eq_of_not_lt (fun e =>
        gap _ (Or.inr b.first_pin) ⟨hl.trans_lt hd,e⟩)
      have h₁ := fiber_dist h.1 hm.1 hz (a.pins_in_graph a.last_pin) el
      have h₂ := fiber_dist h.2.1 hm.2 (b.pins_in_graph b.first_pin) hw er
      rw [el,← er]
      linarith only [dist_triangle z.2 a.last.2 w.2,dist_triangle a.last.2 b.first.2 w.2,
        h₁,h₂,h.2.2.2]
    · exact False.elim (h.2.2.1.not_ge ((times h.2.1 hz).1.trans (ht.trans (times h.1 hw).2)))
    · exact hb h.2.1 hm.2 hz hw (fun u hu => gap u (Or.inr hu))

end Partition
end Shortcut.Banakh
