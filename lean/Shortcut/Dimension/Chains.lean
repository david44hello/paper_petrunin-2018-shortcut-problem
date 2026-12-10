/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Shortcut.Dimension.Threshold

/-! # The finite subcontinuum-chain cost at a prescribed mesh -/

@[expose] public section
noncomputable section
namespace Shortcut
open Set Metric MeasureTheory
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- One free passage inside a marked compact connected set of small diameter. -/
structure ChainLink (X : Type*) [MetricSpace X] (e : ℝ) where
  carrier : Set X
  compact : IsCompact carrier
  connected : IsConnected carrier
  small : diam carrier < e
  entry : X
  exitPoint : X
  entry_mem : entry ∈ carrier
  exit_mem : exitPoint ∈ carrier

namespace ChainLink
variable {e : ℝ}

def lastPoint (p : X) : List (ChainLink X e) → X
  | [] => p
  | c :: cs => lastPoint c.exitPoint cs

def paid (p : X) : List (ChainLink X e) → ℝ
  | [] => 0
  | c :: cs => dist p c.entry + paid c.exitPoint cs

theorem lastPoint_append_one (p : X) (cs : List (ChainLink X e)) (c : ChainLink X e) :
    lastPoint p (cs ++ [c]) = c.exitPoint := by
  induction cs generalizing p with
  | nil => rfl
  | cons a tl ih => exact ih _

theorem paid_append_one (p : X) (cs : List (ChainLink X e)) (c : ChainLink X e) :
    paid p (cs ++ [c]) = paid p cs + dist (lastPoint p cs) c.entry := by
  induction cs generalizing p with
  | nil => simp [paid,lastPoint]
  | cons a tl ih => simp only [List.cons_append,paid,lastPoint,ih,add_assoc]

/-- A singleton link records an endpoint without adding a free displacement. -/
def point (he : 0 < e) (x : X) : ChainLink X e :=
  ⟨{x},isCompact_singleton,isConnected_singleton,by simpa using he,x,x,rfl,rfl⟩

theorem of_smallChain {p q : X} {s : ℝ} (h : SmallChain e p q s) (he : 0 < e) :
    ∃ cs : List (ChainLink X e), lastPoint p cs = q ∧ paid p cs = s := by
  induction h with
  | start => exact ⟨[],rfl,rfl⟩
  | @jump x s _ y ih =>
    obtain ⟨cs,hx,hc⟩ := ih
    refine ⟨cs ++ [point he y],lastPoint_append_one ..,?_⟩
    rw [paid_append_one,hx,hc]; rfl
  | @inside x s _ C hc hn hd hx y hy ih =>
    obtain ⟨cs,hl,hc'⟩ := ih
    let c : ChainLink X e := ⟨C,hc,hn,hd,x,y,hx,hy⟩
    refine ⟨cs ++ [c],lastPoint_append_one ..,?_⟩
    simp [paid_append_one,hl,hc',c]

theorem to_smallChain {p x : X} {s : ℝ} (h : SmallChain e p x s) (cs : List (ChainLink X e)) :
    SmallChain e p (lastPoint x cs) (s+paid x cs) := by
  induction cs generalizing x s with
  | nil => simpa [lastPoint,paid] using h
  | cons c tl ih =>
    have next := (h.jump c.entry).inside c.carrier c.compact c.connected c.small c.entry_mem c.exit_mem
    simpa [lastPoint,paid,add_assoc] using ih next

end ChainLink

/-- Infimum of the sum of paid jumps between successive subcontinua of
diameter less than e, including the first and last jumps from the endpoints.
Endpoint singletons may be inserted whenever e is positive. -/
def subcontinuumChainDist (e : ℝ) (p q : X) : ℝ≥0∞ :=
  ⨅ cs : List (ChainLink X e), ENNReal.ofReal (ChainLink.paid p cs + dist (ChainLink.lastPoint p cs) q)

/-- The finite-chain, as well as the continuous-trace, conclusion of the
Hausdorff two-null theorem uses the restricted metric of the marked set. -/
theorem subcontinuumChainDist_zero_of_hausdorff_two_null [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hc : IsCompact K) (hn : IsConnected K) (hnull : μH[2] K = 0)
    (p q : K) {e : ℝ} (he : 0 < e) : subcontinuumChainDist e p q = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨s,hs,hchain⟩ := subcontinuum_smallChain hnull Subset.rfl hc hn p q he
    (show 0 < (ε : ℝ) by exact_mod_cast hε)
  obtain ⟨cs,hl,hc'⟩ := ChainLink.of_smallChain hchain he
  have h := iInf_le (fun t : List (ChainLink K e) => ENNReal.ofReal
    (ChainLink.paid p t + dist (ChainLink.lastPoint p t) q)) cs
  rw [hl,hc',dist_self,add_zero] at h
  simpa only [subcontinuumChainDist,zero_add,ENNReal.ofReal_coe_nnreal] using h.trans (ENNReal.ofReal_le_ofReal hs.le)

end Shortcut
