/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Defs
public import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith

/-! # Ordered complementary intervals of a closed time trace -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set

structure TimeTrace where
  carrier : Set ℝ
  closed : IsClosed carrier
  subset_time : carrier ⊆ time
  zero_mem : 0 ∈ carrier
  one_mem : 1 ∈ carrier

namespace TimeTrace

variable (C : TimeTrace)

def left (t : ℝ) := sSup (C.carrier ∩ Iic t)
def right (t : ℝ) := sInf (C.carrier ∩ Ici t)

theorem left_spec {t : ℝ} (ht : t ∈ time) :
    IsGreatest (C.carrier ∩ Iic t) (C.left t) := by
  have hn : (C.carrier ∩ Iic t).Nonempty := ⟨0,C.zero_mem,ht.1⟩
  have hb : BddAbove (C.carrier ∩ Iic t) := ⟨t, fun _ h => h.2⟩
  exact ⟨(C.closed.inter isClosed_Iic).csSup_mem hn hb, fun _ h => le_csSup hb h⟩

theorem right_spec {t : ℝ} (ht : t ∈ time) :
    IsLeast (C.carrier ∩ Ici t) (C.right t) := by
  have hn : (C.carrier ∩ Ici t).Nonempty := ⟨1,C.one_mem,ht.2⟩
  have hb : BddBelow (C.carrier ∩ Ici t) := ⟨t, fun _ h => h.2⟩
  exact ⟨(C.closed.inter isClosed_Ici).csInf_mem hn hb, fun _ h => csInf_le hb h⟩

theorem left_eq {t : ℝ} (ht : t ∈ C.carrier) : C.left t = t :=
  le_antisymm (C.left_spec (C.subset_time ht)).1.2
    ((C.left_spec (C.subset_time ht)).2 ⟨ht,le_rfl⟩)

theorem right_eq {t : ℝ} (ht : t ∈ C.carrier) : C.right t = t :=
  le_antisymm ((C.right_spec (C.subset_time ht)).2 ⟨ht,le_rfl⟩)
    (C.right_spec (C.subset_time ht)).1.2

theorem no_trace_between {t : ℝ} (ht : t ∈ time) :
    Disjoint (Ioo (C.left t) (C.right t)) C.carrier := by
  apply Set.disjoint_left.mpr
  intro u hu hC
  rcases le_total u t with h|h
  · exact hu.1.not_ge ((C.left_spec ht).2 ⟨hC,h⟩)
  · exact hu.2.not_ge ((C.right_spec ht).2 ⟨hC,h⟩)

theorem in_open_gap {t : ℝ} (ht : t ∈ time) (hna : t ∉ C.carrier) :
    t ∈ Ioo (C.left t) (C.right t) := by
  have L := (C.left_spec ht).1
  have R := (C.right_spec ht).1
  exact ⟨lt_of_le_of_ne L.2 (fun h => hna (h ▸ L.1)),
    lt_of_le_of_ne R.2 (fun h => hna (h ▸ R.1))⟩

def gapAt {t : ℝ} (ht : t ∈ time) (hna : t ∉ C.carrier) : Gap C.carrier :=
  ⟨(C.left t,C.right t), C.subset_time (C.left_spec ht).1.1,
    C.subset_time (C.right_spec ht).1.1, (C.in_open_gap ht hna).1.trans (C.in_open_gap ht hna).2,
    Or.inl (C.left_spec ht).1.1, Or.inl (C.right_spec ht).1.1, C.no_trace_between ht⟩

theorem gap_ends (g : Gap C.carrier) : g.val.1 ∈ C.carrier ∧ g.val.2 ∈ C.carrier := by
  exact ⟨g.property.2.2.2.1.elim id (fun h => h.symm ▸ C.zero_mem),
    g.property.2.2.2.2.1.elim id (fun h => h.symm ▸ C.one_mem)⟩

theorem gap_locally_constant (g : Gap C.carrier) {t : ℝ} (ht : t ∈ Ioo g.val.1 g.val.2) :
    C.left t = g.val.1 ∧ C.right t = g.val.2 := by
  have ht' : t ∈ time :=
    ⟨g.property.1.1.trans ht.1.le, ht.2.le.trans g.property.2.1.2⟩
  have L := C.left_spec ht'
  have R := C.right_spec ht'
  have he := C.gap_ends g
  refine ⟨le_antisymm ?_ (L.2 ⟨he.1,ht.1.le⟩), le_antisymm (R.2 ⟨he.2,ht.2.le⟩) ?_⟩
  · by_contra! h
    exact Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨h,lt_of_le_of_lt L.1.2 ht.2⟩ L.1.1
  · by_contra! h
    exact Set.disjoint_left.mp g.property.2.2.2.2.2 ⟨lt_of_lt_of_le ht.1 R.1.2,h⟩ R.1.1

theorem disjoint_gap_interiors {g h : Gap C.carrier} (hne : g ≠ h) :
    Disjoint (Ioo g.val.1 g.val.2) (Ioo h.val.1 h.val.2) := by
  apply Set.disjoint_left.mpr
  intro t hg hh
  have a := C.gap_locally_constant g hg
  have b := C.gap_locally_constant h hh
  exact hne (Subtype.ext (Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)))

end TimeTrace
end Shortcut
