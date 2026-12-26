import Uniform2752AdjustedComparisonP

/-!
# The adjusted P comparison through the wrapper's retry convention

The last paragraph of §4 of `docs/reduction/Uniform2754WorkerThreeAdjusted.md`: "For the retry
convention of the wrapper, show R_k ≤ `retryShare Q (b k)` = n·2^−272 + b(k) in rationals and
retain its debit premise to obtain (7)."

`comparison_of_recordsP_retry` is that route. It is `comparison_of_recordsP_event` with its
`event` premise supplied from two others: the bound `share` on the mean of event (1), and the
`debit` premise of the landed `comparison_of_recordsP`, unchanged. Where the ledger already
carries `debit`, this is the only new input.

This module is only the bridge; drop it and nothing else changes.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (P : _root_.Alias29.U2754.DigestP.Point) (ξ : K → Law E)
    (fail : K → Failures)
    (p : K → E → Physical.BasisP P) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
variable (amount gap raw : K → ℝ≥0∞) (b : K → ℚ)

/-- §4 through the retry convention: the mean of event (1) under `retryShare Q (b k)`, with the
`debit` premise of `comparison_of_recordsP` kept as it stands. -/
theorem comparison_of_recordsP_retry
    (env : ∀ k h, Fresh.Kept.AdjustedEnvironmentP (ξ k) P (p k) (fail k) (x k) (a k)
      (amount k) (raw k) h)
    (hfee : ∀ k e r H, (a k e r H).fee = (Fresh.plan (x k) e).adjustedFee
      ((p k e.1).scene (fail k)).game r H
      (a k e r H).sk (a k e r H).oracle (a k e r H).keep)
    (share : ∀ k, usable (fail k) →
      Fresh.Kept.eventMeanP (ξ k) P (p k) (fail k) (x k) (a k) ≤ Fresh.retryShare Q (b k))
    (debit : ∀ k, usable (fail k) →
      ENNReal.ofReal (Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (law (coinLawP P ξ fail p) Q) (fun k j => (p k j.1.1.1).value)
      (driver Q (families Q (retainedRecordsP P fail p Q x a))) (fun _ _ => 0) Q amount gap :=
  comparison_of_recordsP_event P ξ fail p Q x a amount gap raw env hfee
    (fun k ok => le_trans (add_le_add
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (share k ok))) (le_refl (raw k))) (debit k ok))
    other
#print axioms comparison_of_recordsP_retry
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
