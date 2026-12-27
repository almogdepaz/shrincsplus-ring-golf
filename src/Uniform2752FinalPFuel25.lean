import Uniform2752FinalPScan
import RetryBudget25
import Uniform2752FinalPLedgerPoint2752LP

/-!
# Item 14 at candidate fuel: the weak retry at 2^25 and the trial ledger

Two closed-form pieces of `docs/reduction/Uniform2754WorkerThreeTrial.md`.

**§6, Weak retry.** The candidate scan `Scan2754P.prob` has arbitrary natural fuel. At
`T = 2^25` put `tries25 := prob P h t (2^25) (f.top, ∅) 26`. As in `Scan2754P.once` (fuel
2^26), `lower` with `r = 21` and the allowance give

    1 − tries25 ≤ (1 − 1/120000)^T + (1/8192)^21 ≤ 2^−389 + 2^−273 ≤ 2^−272,

where the R power is bounded by `RetryBudget.perRequest25` after dropping the nonnegative
`D^26`. `once25` is that statement, and `once25_5713` its `K = 5713` instance.

**§5, raw mean ledger.** With bookkeeping regular allowance 18910 and high allowance 1150,
`ledger_point2752LP` applies: `18910 + 1150 ≤ 22400` and `1150 ≤ 3200`. Its two price
premises are the note's (1) mean and high bounds. `ledger_trial` is that instance.

Not here: passing `T = 2^25` through the sample types (`tapeSample`, posted and split). The
note calls that a paper specialization through the definitions.

Named hypotheses: for `once25`, `hK : InScanH H P` and the usable failure `h`, exactly as in
`Scan2754P.once`; for `ledger_trial`, the two premises `mean` and `high` of the note's (1).
Joint satisfiability: those of `Scan2754P.once` and `ledger_point2752LP`, unchanged.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754 (Cache allowance)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P (acc_pos)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (InScanH a0 acc_ge)
open _root_.Uniform2754.Calls.DigestP (acceptance)

variable (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} {f : Failures} (h : usable f)
  (t : _root_.Alias29.U2754.DigestP.Carry P)

/-- The scan at candidate fuel `2^25`. -/
def tries25 := prob P h t (2^25) (f.top,∅) 26

theorem once25 (hK : InScanH H P) : 1 - tries25 P h t ≤ 1/2^272 := by
  have l := lower P h t hK (2^25) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  have r : RetryBudget.R^(2^25) ≤ 1/2^389 :=
    (le_add_of_nonneg_right (pow_nonneg
      (by decide +kernel : 0 ≤ RetryBudget.D) 26)).trans RetryBudget.perRequest25
  exact (add_le_add r le_rfl).trans (by decide +kernel)

/-- The `K = 5713` instance of `once25`. -/
theorem once25_5713 (hK : InScanH 5713 P) : 1 - tries25 P h t ≤ 1/2^272 := once25 P h t hK

#print axioms once25
#print axioms once25_5713
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section

/-- §5: the trial's bookkeeping allowances 18910 and 1150 in `ledger_point2752LP`. -/
theorem ledger_trial
    (mean : Draw2754P.ratio point2752 * actualGrid.sumFee Load.linearFee ≤ 40000/10^6)
    (high : Draw2754P.ratio point2752 * (actualHeavy.pooledCost + 2/10^16) ≤ 1150/10^6) :
    External.LedgerP actualLaw largeLaw 18910 1150 :=
  ledger_point2752LP (by norm_num) (by norm_num) mean high

#print axioms ledger_trial
end
end Short2755.Primary.RootGame.Alias29.Reentry
