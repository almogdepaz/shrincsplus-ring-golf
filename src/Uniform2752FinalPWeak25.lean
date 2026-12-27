import Uniform2752FinalPScheduleLP
import Uniform2752FinalPFuel25
/-!
# The weak schedule at fuel 2^25 (item 14, Trial §6 "Weak retry")

`weakScheduleLP25` is `Strong2754P.weakScheduleLP` (Uniform2752FinalPScheduleLP) with the retry
term at the candidate fuel: `1 − (tries25 P h v.t)^n` in place of `1 − (tries P h v.t)^n`, where
`tries25 = prob P h t 2^25 (f.top,∅) 26` (Uniform2752FinalPFuel25). The proof is the same. The
one change is `once25` (`1 − tries25 ≤ 1/2^272`, Trial §6) in place of `once` inside
`retry_limit`.

Not changed: the posted quote `quote q (Scan2754P.game P (data h) v) a 2^40 w` keeps the game and
tape law as defined on main. Threading T = 2^25 through `params`, `tapeSample` and posted/split,
the "paper specialization" of Trial §6 "Tape", is not done here. So this is the weak schedule with
the 2^25 retry, not the full weak field at fuel 2^25. Following §6, the same `x = tries25` must be
used in the witness payment.

Hypotheses are those of `weakScheduleLP`. Joint satisfiability is as for it: `hE`, `hS` and `hK`
are discharged at K = 5713 by `meanCapEnds_5713` and the scan lemmas, `L` comes from
`ledger_trial` (Fuel25), and `F` from `shortWeak_5713`.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
theorem weakScheduleLP25 (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^127) :
    ∃ w, ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] {f : Failures}
      (h : usable f) (v : Wide.Scan2754P.Input P) (a : Adv Salt Msg Answer) (n : ℕ), n ≤ 2^41 →
      quote q (Wide.Scan2754P.game P (Wide.data h) v) a (2^40) w +
        (1-(Wide.Scan2754P.tries25 P h v.t)^n) ≤ 3*allowanceAt q := by
  obtain ⟨w,small,large,size⟩ : ∃ w : Row, (q ≤ 2^48 → w.cap = 8) ∧
      (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q ∧ q ≤ w.hi) ∧ 2^40+w.cap ≤ Weak.Nmax := by
    by_cases h : q ≤ 2^48
    · exact ⟨Sm.w, fun _ => rfl, fun _ => by omega, by decide +kernel⟩
    obtain ⟨z,hz,l,r⟩ := tightCovered q (by omega) hi
    have := (PrefixMean.numeric z hz).1
    exact ⟨z,fun _ => by omega,fun _ => ⟨hz,l,r⟩,by unfold Weak.Nmax;omega⟩
  refine ⟨w,?_⟩
  intro Msg _ _ f h v a n hn
  refine le_trans (add_le_add (Wide.Scan2754P.fixedCost P (Wide.data h) v a q w ?_) le_rfl)
    (Final2754P.weak_total P F _ (Strong2754P.cleanLP hE P hK L) size
      (Final2754P.Interval.early_limit hS P hK _ (Strong2754P.cleanLP hE P hK L) q lo w
        (fun b => ⟨(large b).1,(large b).2.1⟩))
      (Final2754.retry_limit lo (Wide.Scan2754P.once25 P h v.t hK) hn))
  by_cases b : q ≤ 2^48
  · rw [Final2754.earlyCharge,if_pos b]
    exact Wide.Scan2754P.short P _ _ _ _ _ (small b) b
  · obtain ⟨hw,_,up⟩ := large (by omega)
    exact Wide.Scan2754P.reg P _ _ _ _ _ hw (by omega) up

#print axioms weakScheduleLP25
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
