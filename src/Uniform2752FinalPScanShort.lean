import Uniform2752FinalPScan
import RetryBudget25

/-!
The 2^25 twin of `Scan2754P.tries` and `Scan2754P.once`, as a sibling of the point-free
`Scan2754.triesShort` and `Scan2754.onceShort` (`Uniform2754FinalRetryShort`).

`Uniform2752FinalPScan.lower` is generic in the fuel, so the only change is the budget:
`RetryBudget.perRequest25` (`RetryBudget25`) in place of `RetryBudget.perRequest`, which gives the
same allowance at the scan point,

    1 − x ≤ R^(2^25) + tilt^21 ≤ 2^−389 + 2^−273 ≤ 2^−272,

as in `docs/reduction/Uniform2754WorkerThreeTrial.md`. Nothing in `Uniform2752FinalPScan` or in
`weakBill` is changed, and the fuel 2^26 results keep their statements.
-/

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

/-- Tries at the shorter fuel 2^25, the twin of `tries`. -/
def triesShort := prob P h t (2^25) (f.top,∅) 26

/-- One request at the shorter fuel 2^25, the twin of `once`. -/
theorem onceShort (hK : InScanH H P) : 1 - triesShort P h t ≤ 1/2^272 := by
  have l := lower P h t hK (2^25) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  have r : RetryBudget.R^(2^25) ≤ 1/2^389 :=
    (le_add_of_nonneg_right (pow_nonneg
      (by decide +kernel : 0 ≤ RetryBudget.D) 26)).trans RetryBudget.perRequest25
  exact (add_le_add r le_rfl).trans (by decide +kernel)

/-- The `K = 5713` instance of `onceShort`, the twin of `once_5713`. -/
theorem onceShort_5713 (hK : InScanH 5713 P) : 1 - triesShort P h t ≤ 1/2^272 :=
  onceShort P h t hK
#print axioms onceShort
#print axioms onceShort_5713
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
