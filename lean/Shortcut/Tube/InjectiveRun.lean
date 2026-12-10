/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith

/-! # Injectivity of concatenated families of normal sections -/

@[expose] public section
namespace Shortcut.Tube
open Set
open scoped unitInterval
variable {X V : Type*} [TopologicalSpace X] {a b c : V → X}

def InjectiveRun (D : Set V) (P : ∀ v, Path (a v) (b v)) : Prop :=
  ∀ ⦃v⦄, v ∈ D → ∀ ⦃w⦄, w ∈ D → ∀ s t : I, P v s = P w t → s = t ∧ v = w

theorem injectiveRun_iff {D : Set V} {P : ∀ v, Path (a v) (b v)} :
    InjectiveRun D P ↔ InjOn (fun z : I × V => P z.2 z.1) (univ ×ˢ D) := by
  constructor
  · rintro h ⟨s,v⟩ hv ⟨t,w⟩ hw he
    obtain ⟨rfl,rfl⟩ := h hv.2 hw.2 s t he
    rfl
  · intro h v hv w hw s t he
    have eq := h (x₁ := (s,v)) (x₂ := (t,w)) ⟨mem_univ _,hv⟩ ⟨mem_univ _,hw⟩ he
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

namespace InjectiveRun
variable {D : Set V} {P : ∀ v, Path (a v) (b v)} {Q : ∀ v, Path (b v) (c v)}

theorem symm (hP : InjectiveRun D P) : InjectiveRun D (fun v => (P v).symm) := by
  intro v hv w hw s t he
  obtain ⟨ht,hv⟩ := hP hv hw (unitInterval.symm s) (unitInterval.symm t) he
  exact ⟨by simpa using congrArg unitInterval.symm ht,hv⟩

/-- The two closed swept pieces may share their common end disk. The
hypothesis is a containment of this intersection, with no time information. -/
theorem trans (hP : InjectiveRun D P) (hQ : InjectiveRun D Q)
    (joint : (⋃ v ∈ D, range (P v)) ∩ (⋃ v ∈ D, range (Q v)) ⊆ b '' D) :
    InjectiveRun D (fun v => (P v).trans (Q v)) := by
  have cross {v w} (hv : v ∈ D) (hw : w ∈ D) {s t : I} (e : P v s = Q w t) :
      s = 1 ∧ t = 0 := by
    obtain ⟨u,hu,eq⟩ := joint (a := P v s)
      ⟨mem_iUnion₂.mpr ⟨v,hv,s,rfl⟩,mem_iUnion₂.mpr ⟨w,hw,t,e.symm⟩⟩
    exact ⟨(hP hv hu s 1 (by simpa using eq.symm)).1,
      (hQ hw hu t 0 (by simpa using (e.symm.trans eq.symm))).1⟩
  intro v hv w hw s t eq
  dsimp only at eq
  simp only [Path.trans_apply] at eq
  split_ifs at eq with hs ht ht
  · obtain ⟨e,rfl⟩ := hP hv hw _ _ eq
    have et := congrArg Subtype.val e
    change 2*(s:ℝ) = 2*(t:ℝ) at et
    exact ⟨Subtype.ext (by linarith),rfl⟩
  · have e := congrArg Subtype.val (cross hv hw eq).2
    change 2*(t:ℝ)-1 = 0 at e
    exact False.elim (ht (by linarith))
  · have e := congrArg Subtype.val (cross hw hv eq.symm).2
    change 2*(s:ℝ)-1 = 0 at e
    exact False.elim (hs (by linarith))
  · obtain ⟨e,rfl⟩ := hQ hv hw _ _ eq
    have et := congrArg Subtype.val e
    change 2*(s:ℝ)-1 = 2*(t:ℝ)-1 at et
    exact ⟨Subtype.ext (by linarith),rfl⟩

end InjectiveRun
end Shortcut.Tube
