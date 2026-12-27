import Uniform2752FinalPTopPoint36StoreUAV
import Uniform2752MaskFirstFacts
/-!
# The 2,752 security statement, hypotheses as in the MachineReader note

`security_2752`: `actual ≤ Q · 2^-127` from `witnessed_point2752_36cStoreUAV` (StoreUAC with
`CellDataV`: rootCost against the checked page V, no Model) with A = ∅,
keys and fail of MachineReader §2 (`avgKeys nu (original D)`, `productFail (L2752 D) (W2752 …)`),
the law from the per-row facts (`law_of_facts`), n and gap zero (§5.3), a = 20000, dd = 1150,
c = 7046.28/10^6 (§6). Its hypotheses are exactly the named list of the note:

* **local image arguments, §2** — W* rows `Ut Us Ub Uo` (`UpperRow`, `OwnerRow`), and the
  first passes through `UpperFacts`/`OwnerFacts` `ft fs fb fo` (machine premise `issue`);
* **signer visit, verifier traces, honest completeness, §§1, 3–5** — the reader's
  `coin v adv amount`, `cmp : Comparison …` (§4.2, at n = 0 and gap = 0), `top` in the form
  `actual ≤ β · E amount` ((6) of §5.3), and `low`, `hi` (§1);
* **the three receipts, §6** — `D` (cell data at every cell, as `CellDataV`; whatever Product
  premise it carries is the caller's: `security_2752_storeUAC` takes the 33 `RootCostV`
  comparisons, `security_2752_threeLane`/`security_2752_targets` the 99 `TBounds`),
  `hM1 : M₁ ≤ 10375`, `hH1 : H₁ ≤ 713.58`; and the column sums of `D` (`colMean`, `colFee`,
  `colDiag`, Columns §4), which are readouts of `D` (proved for the targets in
  `Uniform2752ColumnsTargets`).

Instantiate at `Dm := D⁺` (MachineReader correction): layout, original, first passes, law and
keys are all taken at the same `Dm`.

Classifier soundness is presupposed by the intended `Ut Us Ub Uo` and facts (not a Lean
hypothesis); see `Uniform2752FinalPTops2752`.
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
open Draw2754P.FundedOffPoint

namespace Columns
variable (D : ∀ k i, (k,i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i)

/-- The ordinary mean column `C m` of Columns (1). -/
def meanCol : Reentry.Rates := fun k i => Load.unitCap k * (D k i (Set.notMem_empty _)).meanRoot
/-- The ordinary fee column `C f` of Columns (1). -/
def feeCol : Reentry.Rates := fun k i => Load.unitCap k * (D k i (Set.notMem_empty _)).feeRoot

theorem tableCost_add (r s : Reentry.Rates) :
    Reentry.tableCost (fun k i => r k i + s k i) = Reentry.tableCost r + Reentry.tableCost s := by
  simp only [Reentry.tableCost, mul_add, Finset.sum_add_distrib]

theorem qMean_eq : Uniform2754.ChainDetailed.qMeanSV ∅ D = fun k i => repairRate k i + meanCol D k i := by
  funext k i
  simp only [Uniform2754.ChainDetailed.qMeanSV, meanCol, Set.mem_empty_iff_false, dif_neg not_false]

theorem qFee_eq : Uniform2754.ChainDetailed.qFeeSV ∅ D = fun k i => repairRate k i + feeCol D k i := by
  funext k i
  simp only [Uniform2754.ChainDetailed.qFeeSV, feeCol, Set.mem_empty_iff_false, dif_neg not_false]
end Columns

variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
    (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
    (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

/-- **The 2,752 security statement** with the MachineReader note's named inputs (module doc). -/
theorem security_2752
    -- local image arguments (§2): W* rows are the variables `Ut Us Ub Uo`; first passes:
    (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
    -- receipts (§6): cell data, M₁, H₁ and the column sums of the cell data
    (D : ∀ k i, (k,i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (colMean : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.meanCol D) ≤ 29625/10^6)
    (colFee : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.feeCol D) +
      (30980811/151000000000000 : ℚ) ≤ 9625/10^6)
    (colDiag : Draw2754P.ratio point2752 *
      Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ D) ≤ 704628/10^8)
    -- the reader (§§1, 3–5): signer visit, verifier traces, honest completeness
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (cmp : Comparison point2752
      (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm)
        (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
      coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
    (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu
        (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have hr2 : Draw2754P.ratio point2752 = 5713/4002 := by
    unfold Draw2754P.ratio; rw [point2752_K]; norm_num
  have hrep : Draw2754P.ratio point2752 * Reentry.tableCost repairRate ≤ 10375/10^6 := by
    rw [hr2]; linarith
  refine witnessed_point2752_36cStoreUAV _ _ coin v adv (fun _ _ => 0) Q amount (fun _ => 0) actual
    ∅ D (a := 20000) (dd := 1150) (by norm_num) le_rfl ?hm ?hr ?hh (704628/10^8) colDiag
    (by norm_num) low cmp hi
    (_root_.Uniform2752.Reuse.Mask.law_of_facts Ut Us Ub Uo ft fs fb fo)
    (fun _ _ => by norm_num) ?loss ?top
  case hm =>
    rw [Columns.qMean_eq, Columns.tableCost_add, mul_add]; linarith
  case hr =>
    rw [Columns.qFee_eq, Columns.tableCost_add, mul_add]; linarith
  case hh =>
    rw [hr2]; linarith
  case loss =>
    rw [expectedValue_const (by simp)]; exact bot_le
  case top =>
    exact top.trans le_add_self

#print axioms security_2752
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
