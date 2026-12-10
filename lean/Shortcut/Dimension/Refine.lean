/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Subdivision

/-! # Subdividing time so that every jump costs at most its allotted duration -/

@[expose] public section
noncomputable section
namespace Shortcut.Banakh
open Set Metric MeasureTheory

variable {X : Type*} [MetricSpace X]

private theorem cost_nonneg {e : ℝ} {p q : X} {s : ℝ} (h : SmallChain e p q s) : 0 ≤ s := by
  induction h with
  | start => rfl
  | jump _ _ ih => exact add_nonneg ih dist_nonneg
  | inside _ _ _ _ _ _ _ ih => exact ih

private theorem split_time {B a b s d : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : s+d < B*(b-a)) :
    ∃ c u, a < c ∧ c < u ∧ u < b ∧ s < B*(c-a) ∧ d ≤ B*(u-c) := by
  have small : s/B+d/B < b-a := by
    rw [← add_div,div_lt_iff₀ hB]
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between (show a+s/B < b-d/B by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_between (show c+d/B < b by linarith)
  exact ⟨c,u,by linarith [div_nonneg hs hB.le],by linarith [div_nonneg hd hB.le],hu',
    by rw [mul_comm,← div_lt_iff₀ hB]; linarith,
    by rw [mul_comm,← div_le_iff₀ hB]; linarith⟩

/-- Realize a finite chain in a subcontinuum on any time interval which can
pay its total jump cost. Each leaf is itself a subcontinuum of the parent. -/
private theorem chain_partition {C : Set X} {p q : C} {e s : ℝ} (h : SmallChain e p q s)
    (he : 0 < e) {B : ℝ} (hB : 0 < B) {a b : ℝ} (room : s < B*(b-a)) :
    ∃ P : Partition X, P.first = (a,p.val) ∧ P.last = (b,q.val) ∧ P.valid B ∧ P.mesh e ∧
      ∀ z ∈ P.graph, z.2 ∈ C := by
  induction h generalizing a b with
  | start =>
    have hab : a < b := sub_pos.mp (pos_of_mul_pos_right room hB.le)
    let c : Cell X := ⟨(a,p),(b,p),hab,{p.val},isCompact_singleton,isConnected_singleton,rfl,rfl⟩
    exact ⟨.one c,rfl,rfl,trivial,by simpa [Partition.mesh,c] using he.le,
      fun z hz => (show z.2 = p.val from hz.2) ▸ p.property⟩
  | @jump x s h y ih =>
    obtain ⟨c,u,hac,hcu,hub,room',pay⟩ := split_time hB (cost_nonneg h) dist_nonneg room
    obtain ⟨P,fp,lp,vp,mp,sp⟩ := ih room'
    let tail : Cell X := ⟨(u,y),(b,y),hub,{y.val},isCompact_singleton,isConnected_singleton,rfl,rfl⟩
    refine ⟨.join P (.one tail),fp,rfl,⟨vp,trivial,?_,?_⟩,⟨mp,?_⟩,?_⟩
    · simpa [lp,Partition.first,tail] using hcu
    · change dist (x:X) (y:X) ≤ B*(u-c) at pay
      simpa [lp,Partition.first,tail] using pay
    · simpa [Partition.mesh,tail] using he.le
    · intro z hz
      rcases hz with hz|hz
      · exact sp z hz
      · exact (show z.2 = y.val from hz.2) ▸ y.property
  | @inside x s h D hc hn hd hx y hy ih =>
    obtain ⟨c,u,hac,hcu,hub,room',pay⟩ := split_time hB (cost_nonneg h) (le_refl (0:ℝ))
      (by simpa using room)
    obtain ⟨P,fp,lp,vp,mp,sp⟩ := ih room'
    let S : Set X := Subtype.val '' D
    let tail : Cell X := ⟨(u,x),(b,y),hub,S,hc.image continuous_subtype_val,hn.image _ continuous_subtype_val.continuousOn,
      mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
    refine ⟨.join P (.one tail),fp,rfl,⟨vp,trivial,?_,?_⟩,⟨mp,?_⟩,?_⟩
    · simpa [lp,Partition.first,tail] using hcu
    · simpa [lp,Partition.first,tail] using pay
    · change diam (Subtype.val '' D) ≤ e
      rw [isometry_subtype_coe.diam_image]
      exact hd.le
    · intro z hz
      rcases hz with hz|hz
      · exact sp z hz
      · obtain ⟨v,_,hv⟩ := hz.2
        exact hv ▸ v.property

/-- One refinement preserves the old pins, while its compact graph shrinks. -/
def Refines (Q P : Partition X) : Prop :=
  Q.first = P.first ∧ Q.last = P.last ∧ Q.graph ⊆ P.graph ∧ P.pins ⊆ Q.pins

/-- Small continua and short jumps join every pair in every subcontinuum,
with the new mesh and jump budget independently prescribed. -/
def HereditarySmallChains (K : Set X) : Prop :=
  ∀ C ⊆ K, IsCompact C → IsConnected C → ∀ p q : C, ∀ e η : ℝ, 0 < e → 0 < η →
    ∃ s < η, SmallChain e p q s

theorem refine_partition {K : Set X} (chains : HereditarySmallChains K) {B : ℝ} (hB : 0 < B) (P : Partition X) (hp : P.valid B)
    (inK : ∀ z ∈ P.graph, z.2 ∈ K) {e : ℝ} (he : 0 < e) :
    ∃ Q : Partition X, Refines Q P ∧ Q.valid B ∧ Q.mesh e := by
  induction P with
  | one c =>
    have sub : c.carrier ⊆ K := fun x hx => inK (c.first.1,x) ⟨left_mem_Icc.mpr c.lt_time.le,hx⟩
    have hr := mul_pos hB (sub_pos.mpr c.lt_time)
    obtain ⟨s,hs,chain⟩ := chains c.carrier sub c.compact c.connected
      ⟨_,c.start_mem⟩ ⟨_,c.end_mem⟩ e _ he hr
    obtain ⟨Q,f,l,v,m,inside⟩ := chain_partition chain he hB hs
    change Q.first = c.first at f
    change Q.last = c.last at l
    refine ⟨Q,⟨f,l,?_,?_⟩,v,m⟩
    · intro z hz
      have t := Partition.times v hz
      rw [f,l] at t
      exact ⟨t,inside z hz⟩
    · intro z hz
      rcases hz with hz|hz
      · rw [show z = c.first from hz,← f]; exact Q.first_pin
      · rw [show z = c.last from hz,← l]; exact Q.last_pin
  | join a b ha hb =>
    obtain ⟨A,⟨af,al,ag,ap⟩,va,ma⟩ := ha hp.1 (fun z hz => inK z (Or.inl hz))
    obtain ⟨D,⟨df,dl,dg,dp⟩,vd,md⟩ := hb hp.2.1 (fun z hz => inK z (Or.inr hz))
    refine ⟨.join A D,⟨af,dl,union_subset_union ag dg,union_subset_union ap dp⟩,
      ⟨va,vd,?_,?_⟩,ma,md⟩
    · rw [al,df]; exact hp.2.2.1
    · rw [al,df]; exact hp.2.2.2

end Shortcut.Banakh
