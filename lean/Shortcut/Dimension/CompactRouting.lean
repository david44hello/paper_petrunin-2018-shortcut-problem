/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Tube.Routing

/-! # Joint continuity of swept paths under concatenation and transverse substitution -/

@[expose] public section
noncomputable section
namespace Shortcut.Tube
open Set
open scoped unitInterval

namespace SweepGeometry
variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]

def swept {a b : V → X} (P : ∀ v, Path (a v) (b v)) (D : Set V) := ⋃ v ∈ D, range (P v)
def Joint {a b : V → X} (P : ∀ v, Path (a v) (b v)) : Prop :=
  Continuous fun z : V × I => P z.1 z.2

theorem Joint.compact_swept {a b : V → X} {P : ∀ v, Path (a v) (b v)} (h : Joint P)
    (D : Set V) (hD : IsCompact D) : IsCompact (swept P D) := by
  have he : swept P D = (fun z : V × I => P z.1 z.2) '' (D ×ˢ univ) := by
    ext x
    simp [swept]
  rw [he]
  exact (hD.prod isCompact_univ).image h

theorem Joint.trans {a b c : V → X} {P : ∀ v, Path (a v) (b v)} {Q : ∀ v, Path (b v) (c v)}
    (h : Joint P) (h' : Joint Q) : Joint fun v => (P v).trans (Q v) :=
  Path.trans_continuous_family P h Q h'

theorem Joint.symm {a b : V → X} {P : ∀ v, Path (a v) (b v)} (h : Joint P) :
    Joint fun v => (P v).symm := Path.symm_continuous_family P h

theorem Joint.map {a b : V → X} {P : ∀ v, Path (a v) (b v)} (h : Joint P)
    {f : X → Y} (hf : Continuous f) : Joint fun v => (P v).map hf := hf.comp h

theorem Joint.pull {a b : V → X} {P : ∀ v, Path (a v) (b v)} (h : Joint P)
    {f : Y → V} (hf : Continuous f) : Joint fun y => P (f y) :=
  (show Continuous (fun z : V × I => P z.1 z.2) from h).comp
    ((hf.comp continuous_fst).prodMk continuous_snd)

abbrev BendOK {A B : Port} (e : Bend A B) := Joint e.run

attribute [local fun_prop] continuous_signedVec

theorem roundBend_ok (P : Port) (plane side rad : ℝ) (p q : Space 2) (f g : Signs) :
    BendOK (roundBend P plane side rad p q f g) := by
  unfold BendOK roundBend
  apply Joint.map (hf := continuous_fst.prodMk (P.continuous.comp continuous_snd))
  apply Joint.trans
  · apply Joint.trans
    · unfold Joint
      dsimp [quarter]
      fun_prop (disch := continuity)
    · unfold Joint
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
      fun_prop (disch := continuity)
  · apply Joint.symm
    unfold Joint
    dsimp [quarter]
    fun_prop (disch := continuity)

def All {L : Port → Port → Type} (P : ∀ {A B}, L A B → Prop) :
    ∀ {A B}, Sweep L A B → Prop
  | _,_, .one l => P l
  | _,_, .three l e m e' r => All P l ∧ BendOK e ∧ All P m ∧ BendOK e' ∧ All P r

theorem all_subst {L J : Port → Port → Type} {P : ∀ {A B}, L A B → Prop}
    {Q : ∀ {A B}, J A B → Prop} (p q : Port)
    (lift : ∀ {A B}, L A B → Sweep J (A.comp p) (B.comp q))
    (h : ∀ {A B} (l : L A B), P l → All Q (lift l)) {A B} (s : Sweep L A B)
    (hs : All P s) : All Q (s.subst p q lift) := by
  induction s with
  | one l => exact h l hs
  | three _ _ _ _ _ ha hb hc =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs
    exact ⟨ha h1,h2.pull q.continuous,hb h3,h4.pull p.continuous,hc h5⟩

theorem joint_run {L : Port → Port → Type} (P : ∀ {A B}, L A B → Prop)
    (leg : ∀ {A B}, L A B → ∀ x y : ℝ, ∀ v : Space 2, Path (x,A v) (y,B v))
    (h : ∀ {A B} (l : L A B), P l → ∀ x y, Joint (leg l x y))
    {A B} (s : Sweep L A B) (hs : All P s) (x y : ℝ) : Joint (s.run leg x y) := by
  induction s generalizing x y with
  | one l => exact h l hs x y
  | three _ r _ l _ ha hb hc =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs
    exact ((((ha h1 x r.station).trans h2).trans (hb h3 l.station r.station).symm).trans h4).trans
      (hc h5 l.station y)

theorem joint_rod {A B : Port} (l : Rod A B) (x y : ℝ) : Joint (l.run x y) := by
  cases l
  unfold Joint
  simp only [Rod.run,Path.segment_apply,AffineMap.lineMap_apply_module]
  fun_prop

end SweepGeometry
end Shortcut.Tube
