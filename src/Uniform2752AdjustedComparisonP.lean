import Uniform2752AdjustedLinearity
import Uniform2752FinalPComparisonOfRecordsP

/-!
# The P comparison with the adjusted mean

§4 of `docs/reduction/Uniform2754WorkerThreeAdjusted.md`.

`Uniform2752FinalPComparisonOfRecordsP.comparison_of_recordsP` cannot be reused with the
fee (3): its `EnvironmentP.retry` bounds the mean of the **untrimmed** fees, which the
fee (3) makes false. This module keeps that theorem untouched and states the variant the
note asks for. `AdjustedEnvironmentP` is `EnvironmentP` without `retry`, so the observed
comparison (6) is unchanged, and the payment premise is (7) on the adjusted mean

    C_k = (retainedRecordsP ... k).actual (coinLawP ... k)

itself. `comparison_of_recordsP_event` is the same statement with the mean of event (1)
in place of C_k, which is the weaker premise by `bookP_actual_le`.

Open: `Retained.valid` on every kept winner (a hypothesis of the records, as in
`Uniform2752AdjustedFee`), and the bound on R_k, which is the `event` premise here.
Neither is proved anywhere in this module.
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
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family Trial)
open _root_.Uniform2754.Compiler.Tape (fair)
namespace Kept
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {E : Type} [Fintype E] (ξ : Law E) (P : _root_.Alias29.U2754.DigestP.Point)
variable {Q : ℕ} (p : E → BasisP P) (f : Failures) (v : E → Dispatch Q)
variable (a : ∀ e r H, (plan v e).Retained ((p e.1).scene f).game r H)

/-- `EnvironmentP` without `retry`: the observed comparison (6) and nothing about the
fee mean. The fee (3) makes `retry` false, so it cannot be a field here. -/
structure AdjustedEnvironmentP (amount raw : ℝ≥0∞) (h : usable f) where
  g : E → Starts → Table → Rows → ℚ
  nf : ∀ e r T u, 0 ≤ g e r T u
  rawLaw : amount ≤ rawAverage ξ (originalScenesP P (f:=f) p) g + raw
  cover : ∀ e r T, ∀ fib ∈ support (SF (encodedP P (f:=f) p e)), ∀ H ∈ support (ST (encodedP P (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAtP P p f v a ((e,fib),r,H) T

/-- (6) alone, from the four fields above; this is `accountP` without its second part. -/
theorem rawAccountP {amount raw : ℝ≥0∞} {h : usable f}
    (env : AdjustedEnvironmentP ξ P p f v a amount raw h) :
    amount ≤ ENNReal.ofReal ((bookP P p f v a).audit.amount (outerLawP ξ P p f):ℝ) + raw :=
  env.rawLaw.trans (add_le_add (raw_fitP ξ P p f v a h env.g env.nf env.cover) le_rfl)

/-- The mean of event (1) at one input, over the tape. -/
def gainP (i : InputAt (E × FibTab)) (T : Table) : ℚ :=
  (plan v i.1).gainMean ((p i.1.1).scene f).game i.2.1 i.2.2
    (a i.1 i.2.1 i.2.2).sk (a i.1 i.2.1 i.2.2).oracle (a i.1 i.2.1 i.2.2).keep T

/-- The mean of the overlap flag `1[L = P = 1]` at one input, over the tape. -/
def overlapP (i : InputAt (E × FibTab)) (T : Table) : ℚ :=
  (plan v i.1).overlapMean ((p i.1.1).scene f).game i.2.1 i.2.2 T

/-- R_k: the mean of event (1) in the order of integration of `Family.actual`. -/
def eventMeanP : ℚ :=
  mean (outerLawP ξ P p f) (bookP P p f v a).audit.supply (bookP P p f v a).audit.emit
    (gainP P p f v a)

/-- The overlap mean of (5). -/
def overlapMeanP : ℚ :=
  mean (outerLawP ξ P p f) (bookP P p f v a).audit.supply (bookP P p f v a).audit.emit
    (overlapP P p f v)

variable (hfee : ∀ e r H, (a e r H).fee = (plan v e).adjustedFee ((p e.1).scene f).game r H
  (a e r H).sk (a e r H).oracle (a e r H).keep)

include hfee in
/-- (5): `C_k = R_k − E 1[L = P = 1]`. -/
theorem bookP_actual_adjusted :
    (bookP P p f v a).actual (outerLawP ξ P p f) =
      eventMeanP ξ P p f v a - overlapMeanP ξ P p f v a :=
  Family.actual_sub _ _ _ _ (fun i U =>
    Trial.actualSide_adjusted _ _ _ _ (hfee i.1 i.2.1 i.2.2) rfl U)

include hfee in
/-- (5) as an inequality: the overlap saving may be dropped, and only dropped once. -/
theorem bookP_actual_le :
    (bookP P p f v a).actual (outerLawP ξ P p f) ≤ eventMeanP ξ P p f v a :=
  Family.actual_le _ _ _ _
    (fun i U => Trial.actualSide_adjusted _ _ _ _ (hfee i.1 i.2.1 i.2.2) rfl U)
    (fun i U => (plan v i.1).overlapMean_nn _ _ _ U)
#print axioms rawAccountP
#print axioms bookP_actual_adjusted
#print axioms bookP_actual_le
end Kept
end Fresh

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (P : _root_.Alias29.U2754.DigestP.Point) (ξ : K → Law E)
    (fail : K → Failures)
    (p : K → E → Physical.BasisP P) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
variable (amount gap raw : K → ℝ≥0∞)

/-- §4: `comparison_of_recordsP` with the adjusted mean C_k in place of
`EnvironmentP.retry`. The records, the coin, the input and the driver are those of
`comparison_of_recordsP`, and the additional counter is still identically zero. -/
theorem comparison_of_recordsP_adjusted
    (env : ∀ k h, Fresh.Kept.AdjustedEnvironmentP (ξ k) P (p k) (fail k) (x k) (a k)
      (amount k) (raw k) h)
    (pay : ∀ k, usable (fail k) →
      ENNReal.ofReal ((retainedRecordsP P fail p Q x a k).actual (coinLawP P ξ fail p k):ℝ) +
        raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (law (coinLawP P ξ fail p) Q) (fun k j => (p k j.1.1.1).value)
      (driver Q (families Q (retainedRecordsP P fail p Q x a))) (fun _ _ => 0) Q amount gap := by
  let A := retainedRecordsP P fail p Q x a
  let μ := coinLawP P ξ fail p
  have pass (k : K) (ok : usable (fail k)) (z : ℚ)
      (c : (A k).audit.amount (μ k) ≤ z + (A k).actual (μ k)) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + gap k := by
    have dc := Fresh.Kept.rawAccountP (ξ k) P (p k) (fail k) (x k) (a k) (env k ok)
    refine dc.trans ?_
    have u := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr c :
      ((A k).audit.amount (μ k):ℝ) ≤ ((z + (A k).actual (μ k):ℚ):ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (pay k ok)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    have ok : usable (fail k) := by unfold strong at h; unfold usable; omega
    apply pass k ok
    have quote := (A k).pays (μ k) L w hl
    have eq : (A k).game = (fun e => (Strong2754P.postedMasked P (p k e.1).value (fail k) h).game) :=
      funext fun e => (p k e.1).main_game _ h
    rw [eq] at quote
    exact quote
  intro w k ns h
  apply pass k h
  simp only [Strong2754P.rareCost,pow_zero,sub_self,add_zero]
  have quote := (A k).pays (μ k) (2^40) w (.inl rfl)
  have eq : (A k).game = (fun e => Wide.Scan2754P.game P (Wide.data h) (p k e.1).value) :=
    funext fun e => (p k e.1).rare_game _ ns h
  rw [eq] at quote
  exact quote

/-- §4 with (7) stated on R_k, the mean of event (1): the premise the note offers. -/
theorem comparison_of_recordsP_event
    (env : ∀ k h, Fresh.Kept.AdjustedEnvironmentP (ξ k) P (p k) (fail k) (x k) (a k)
      (amount k) (raw k) h)
    (hfee : ∀ k e r H, (a k e r H).fee = (Fresh.plan (x k) e).adjustedFee
      ((p k e.1).scene (fail k)).game r H
      (a k e r H).sk (a k e r H).oracle (a k e r H).keep)
    (event : ∀ k, usable (fail k) →
      ENNReal.ofReal (Fresh.Kept.eventMeanP (ξ k) P (p k) (fail k) (x k) (a k):ℝ) +
        raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (law (coinLawP P ξ fail p) Q) (fun k j => (p k j.1.1.1).value)
      (driver Q (families Q (retainedRecordsP P fail p Q x a))) (fun _ _ => 0) Q amount gap :=
  comparison_of_recordsP_adjusted P ξ fail p Q x a amount gap raw env
    (fun k ok => le_trans (add_le_add (ENNReal.ofReal_le_ofReal
      (Rat.cast_le.mpr (Fresh.Kept.bookP_actual_le (ξ k) P (p k) (fail k) (x k) (a k) (hfee k))))
      (le_refl (raw k))) (event k ok)) other
#print axioms comparison_of_recordsP_adjusted
#print axioms comparison_of_recordsP_event
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
