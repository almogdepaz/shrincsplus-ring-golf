import Uniform2752FinalPTops2752
import Uniform2752MaskFirstFacts
import Uniform2752ComparisonBills
/-!
# The 2,752 security statement at the concrete mask

`security_2752`: one statement, `actual ≤ Q · 2^-127`, whose hypotheses are exactly what remains
(see its docstring). Route: Comparison (the `*_2752` Comparison top), with the key law from the
per-row facts and the short and weak bills derived from the Comparison. The other six `*_2752`
tops compose the same way (the law part is identical); this module states the Comparison route.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
noncomputable section

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
include Ut Us Ub Uo
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

/-- **The 2,752 security statement** on the Comparison route at the concrete mask.

Conclusion: `actual ≤ Q · 2^-127`. Everything is composed: the key law from the per-row facts
(`law_of_facts` / `firstPasses_of_facts`), the short and weak bills from the Comparison
(`short_of_comparison` with `shortWeak_interval ends_5713 point2752 point2752_inScan`,
`weak_of_comparison`), and `witnessed_point2752_36cComparison_2752`.

What remains is exactly the hypothesis list:
* W* data: `Ut Us Ub` (`UpperRow`: enabled, e, zeros with `enabled_hi`, `e_hi`) and `Uo`
  (`OwnerRow`: the owner's physical bit, `exitOne`, `t`, `nb` with `t_hi`, `nb_F`).
* Per-row facts `ft fs fb fo` (`UpperFacts`, `OwnerFacts`): the §2 constructions, the `loss`
  counts (LocalRows §§3.3–3.4) and the MACHINE PREMISES `issue` (LocalRows §§4–5).
* The reader: `coin v adv n amount gap` with `cmp : Comparison …` (MaskCosts §3), the counter
  bound `hn` on support coins, `loss` (the gap mean) and `top` (the bridge to `actual`).
* Numeric receipts: `cellMean cellFee total hd hm hr hh cellDiag hcol hc` (the ledger table at
  point2752) and `low`, `hi` (the range of Q).
* Not a Lean hypothesis, but presupposed by the intended `Ut Us Ub Uo` and facts: classifier
  soundness (the signer's chain, HT3 and coefficient packets classify as the kinds of G, and its
  tips, joins, judge draws and owner packets as the block kinds of `classes2752`).
-/
theorem security_2752 {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3) (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1) (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFee k i)
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap)
    (hn : ∀ k i, 0 < (coin k).wt i → n k i ≤ 2^41)
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cComparison_2752 Ut Us Ub Uo
    (fun ρ _ => _root_.Uniform2752.Reuse.Mask.firstPasses_of_facts Ut Us Ub Uo ρ (ft ρ) (fs ρ) (fb ρ) (fo ρ))
    coin v adv n Q amount gap actual cellMean cellFee total hd hm hr hh quoteDiag cellDiag c hcol hc
    low cmp hi
    (short_of_comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap
      (shortWeak_interval ends_5713 point2752 point2752_inScan) cmp)
    (weak_of_comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap cmp hi hn)
    loss top

#print axioms security_2752
end
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
