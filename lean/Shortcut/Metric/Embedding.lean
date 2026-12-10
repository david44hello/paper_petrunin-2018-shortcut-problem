/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Metric.Ambient
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Pushforward of shortcuts and explicit inclusion in higher dimensions -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map that is Lipschitz on the marked set alone transports the shortcut
bound between real normed spaces, including when the Lipschitz constant is zero. -/
theorem shortcutDist_lipschitz {K : Set E} {L : Set F} (hK : IsClosed K) (hL : IsClosed L)
    {p q : E} (hp : p ∈ K) (hq : q ∈ K) {c : ℝ≥0} (f : E → F)
    (hf : LipschitzOnWith c f K) (hm : MapsTo f K L) :
    shortcutDist L (f p) (f q) ≤ c * shortcutDist K p q := by
  let seg : Curve p q := ⟨fun t : ℝ => (1-t) • p + t • q, by fun_prop, by simp, by simp⟩
  let _ : Nonempty (ChordTrace K p q) := ⟨restrictToTrace hK hp hq seg⟩
  rw [shortcutDist_eq_intrinsicDist hL (hm hp) (hm hq), shortcutDist_eq_intrinsicDist hK hp hq]
  change _ ≤ c * ⨅ a : ChordTrace K p q, chordSum a.times.carrier a.value
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro a
  let b : ChordTrace L (f p) (f q) := ⟨a.times, f ∘ a.value,
    hf.continuousOn.comp a.continuous a.maps, hm.comp a.maps, congrArg f a.start, congrArg f a.finish⟩
  apply (iInf_le (fun t : ChordTrace L (f p) (f q) => chordSum t.times.carrier t.value) b).trans
  unfold chordSum
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro g
  have e := a.times.gap_ends g
  exact hf (a.maps e.1) (a.maps e.2)

/-- Append zero coordinates in Euclidean space. -/
def zeroPad {m : ℕ} (k : ℕ) (x : Space m) : Space (m+k) :=
  WithLp.toLp 2 (Fin.append (fun i => x i) (fun _ : Fin k => (0 : ℝ)))

theorem zeroPad_isometry (m k : ℕ) : Isometry (zeroPad (m := m) k) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_add]
  simp [zeroPad]

theorem zeroPad_cube {m k : ℕ} : MapsTo (zeroPad (m := m) k) cube cube := by
  intro x hx i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [zeroPad] using hx j
  · simp [zeroPad]

/-- Even continuous shortcuts that use all the new ambient coordinates have
the same infimal outside length as curves in the original space. -/
theorem shortcutDist_zeroPad {m : ℕ} (k : ℕ) {K : Set (Space m)} (hK : IsClosed K)
    {p q : Space m} (hp : p ∈ K) (hq : q ∈ K) :
    shortcutDist (zeroPad k '' K) (zeroPad k p) (zeroPad k q) = shortcutDist K p q := by
  let j := zeroPad (m := m) k
  have hj : Isometry j := zeroPad_isometry m k
  have hc : IsClosed (j '' K) := hj.isClosedEmbedding.isClosedMap _ hK
  have hi (x : Space m) : Function.invFun j (j x) = x := Function.leftInverse_invFun hj.injective x
  have hm : MapsTo (Function.invFun j) (j '' K) K := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [hi]
  have hl : LipschitzOnWith 1 (Function.invFun j) (j '' K) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    simp [hi,hj.edist_eq]
  apply le_antisymm
  · simpa [j] using shortcutDist_lipschitz hK hc hp hq j hj.lipschitzWith.lipschitzOnWith
      (mapsTo_image j K)
  · simpa only [hi,ENNReal.coe_one,one_mul] using shortcutDist_lipschitz hc hK
      (mem_image_of_mem j hp) (mem_image_of_mem j hq) (Function.invFun j) hl hm


/-- Any compact connected example in the three-cube persists, with its exact
shortcut distance and its opposite-face contacts, after adjoining coordinates. -/
theorem example_in_higher_dimensions {K : Set (Space 3)} (hc : IsCompact K) (hn : IsConnected K)
    (hK : K ⊆ cube) {p q : Space 3} (hp : p ∈ K) (hq : q ∈ K) (hp0 : p 0 = 0) (hq1 : q 0 = 1)
    (n : ℕ) (hn3 : 3 ≤ n) :
    ∃ S : Set (Space n), IsCompact S ∧ IsConnected S ∧ S ⊆ cube ∧
      ∃ x ∈ S, ∃ y ∈ S, x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ = 0 ∧
        y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ = 1 ∧
        shortcutDist S x y = shortcutDist K p q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn3
  let j := zeroPad (m := 3) k
  have hj := (zeroPad_isometry 3 k).continuous
  refine ⟨j '' K,hc.image hj,hn.image j hj.continuousOn,?_,j p,mem_image_of_mem j hp,
    j q,mem_image_of_mem j hq,?_,?_,shortcutDist_zeroPad k hc.isClosed hp hq⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact zeroPad_cube (hK hx)
  · change Fin.append (fun i => p i) (fun _ : Fin k => (0:ℝ)) ((0 : Fin 3).castAdd k) = 0
    simpa only [Fin.append_left] using hp0
  · change Fin.append (fun i => q i) (fun _ : Fin k => (0:ℝ)) ((0 : Fin 3).castAdd k) = 1
    simpa only [Fin.append_left] using hq1

end Shortcut
