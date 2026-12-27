import Uniform2752AdjustedFee

/-!
# The kept record lies in the `SignalEvents` branch

`Dispatch.keptRecord` (Uniform2754TransportBottomDriverOuterPhysicalRetained) proves its `active`
field, an `Or`, by `right` inside a `Prop`. So no caller can recover the `SignalEvents`
disjunct from the record. This module exports it, restating that proof
(`positive` and `valid` for the first clause, `compare` for the other two):

* `keptRecord_signalEvents`: for any `a : x.Retained g r h` and class `(R, k)`, the record
  `x.keptRecord g r h a` satisfies `SignalEvents` on `chunk x.status R k` with its own
  reward and fee.
* `adjusted_signalEvents`: the instance at `adjustedRetained`. Its `compare` is discharged by
  `feeOn_eq_one`: at a kept win the adjusted fee is 1, so the clause `fee < 1` never fires.

The same statement for a general `Retained` already exists as `StatusClasses.keptEvents` in
Uniform2754StatusAmount. This module states it on the record's own fields and depends only on
Uniform2752AdjustedFee.

Named hypotheses: none beyond the data of `Retained` and, for the adjusted instance, `valid`
(the argument `adjustedRetained` takes). Joint satisfiability: these are exactly the inputs
`keptRecord` and `adjustedRetained` already take.
-/
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services

namespace Dispatch
attribute [local irreducible] frame opening
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)

theorem keptRecord_signalEvents (a : x.Retained g r h) (R : Table) (k : Mask) :
    SignalEvents ((x.select R k).observed Q g r h) ((x.select R k).cells g r h) Q
      (x.keptRecord g r h a).sk (x.keptRecord g r h a).oracle (chunk x.status R k)
      (x.keptRecord g r h a).reward (x.keptRecord g r h a).fee (x.tag g r h) := by
  show SignalEvents ((x.select R k).observed Q g r h) ((x.select R k).cells g r h) Q
      a.sk a.oracle (chunk x.status R k) (x.keptReward g r h a) a.fee (x.tag g r h)
  have cmp := a.compare R k
  have un := x.uniform R k
  dsimp only at cmp un ⊢
  generalize chunk x.status R k = S at cmp un ⊢
  have hit (U) (z : ℚ) (nz : 0 ≤ z) (p : z < x.keptReward g r h a U) :
      z < 1 ∧ x.wins a.sk a.oracle U ∧ a.keep U := by
    unfold keptReward flag at p
    split at p
    · exact ⟨p,by assumption⟩
    exact (not_lt_of_ge nz p).elim
  refine ⟨fun U _ => a.nn U,?_,?_,?_⟩
  · intro U hU p
    have win := (hit U 0 le_rfl p).2
    have same : x.keptReward g r h a U = x.reward a.sk a.oracle U := by
      unfold keptReward reward flag
      rw [if_pos win,if_pos win.1]
    rw [same] at p ⊢
    exact x.positive g r h a.sk a.oracle R k U (un U hU) (a.valid U win) p
  · intro T t d W w cp n p
    obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
    exact (cmp T t d W w cp n lo b).1
  intro T t d W w cp n p
  obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
  exact (cmp T t d W w cp n lo b).2

theorem adjusted_signalEvents (sk : SecretKey) (oracle : Table → Hash) (keep : Table → Prop)
    (valid : ∀ U, x.wins sk oracle U ∧ keep U → (x.applyAt U).Valid sk oracle U)
    (R : Table) (k : Mask) :
    SignalEvents ((x.select R k).observed Q g r h) ((x.select R k).cells g r h) Q sk oracle
      (chunk x.status R k) (x.keptReward g r h (x.adjustedRetained g r h sk oracle keep valid))
      (x.adjustedFee g r h sk oracle keep) (x.tag g r h) :=
  x.keptRecord_signalEvents g r h (x.adjustedRetained g r h sk oracle keep valid) R k

#print axioms keptRecord_signalEvents
#print axioms adjusted_signalEvents
end Dispatch
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
