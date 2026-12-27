import Uniform2752FinalPTopPoint36RecordsUA
import Uniform2752FinalPTopPoint36RecordsUAC
import Uniform2752FinalPLawFixed
import Uniform2752FinalPTopFixed
/-!
# RecordsUA and RecordsUAC at the fixed-failure key law

As `Uniform2752FinalPTopsFixed`: each top takes `law : Laws keys fail` with `keys`, `fail` free;
`law_fixed z opponent` (Uniform2752FinalPLawFixed) proves
`Laws (original (runDomain z opponent)) (fixedFailures z opponent)` with no hypothesis.
`witnessed_point2752_36cRecordsUA_fixed` and `witnessed_point2752_36cRecordsUAC_fixed` are
`witnessed_point2752_36cRecordsUA` / `…UAC` at `K = Seed (runDomain z opponent)`,
`keys = original (runDomain z opponent)`, `fail = failUA z opponent` (currently `fixedFailures z opponent`, the 2,754 failure test), with
`law` discharged by `lawUA` (`law_fixed`). `failUA` and `lawUA` are the single substitution point for a 2,752 failure set. Every other hypothesis is kept verbatim (statuses as in the two source modules), so
joint satisfiability is as there (not claimed). The `*_run` versions also fix
`amount := observedWin (refreshedTrial z opponent sites) (fun _ => wins Q)` and take `actual` to be the
win probability of the candidate experiment; `top` is then `top_fixed` (Uniform2752FinalPTopFixed),
so its only input is `okRun : ∀ k, LocalMatches z k` (status (c), as there). `env`, `debit` and `other`
are stated at that `amount`; no claim is made that they hold there.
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

variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
/-- The failure assignment the four tops below use: the single substitution point. It is the
2,754 failure test `fixedFailures` for now; a 2,752 failure set replaces this def and `lawUA`. -/
def failUA : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → Failures :=
  Strong2754.JointServices.KeptNet.fixedFailures z opponent

theorem lawUA : Laws (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) (failUA z opponent) :=
  Strong2754.JointServices.KeptNet.law_fixed z opponent

#print axioms lawUA

variable {E : Type} [Fintype E]
    (ξ : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → Law E)
    (p : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene (failUA z opponent k)).game r H)
    (amount gap raw : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → ℝ≥0∞)
    (b : Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsUA_fixed (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (failUA z opponent k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (failUA z opponent k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (failUA z opponent k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cRecordsUA (keys := Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))
    (fail := failUA z opponent) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a)
    (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual)
    A D total hd hm hr hh c hcol hc low env debit other hi
    (lawUA z opponent) loss top

#print axioms witnessed_point2752_36cRecordsUA_fixed

theorem witnessed_point2752_36cRecordsUAC_fixed (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataC k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSC A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSC A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSC A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (failUA z opponent k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (failUA z opponent k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (failUA z opponent k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cRecordsUAC (keys := Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))
    (fail := failUA z opponent) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a)
    (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual)
    A D total hd hm hr hh c hcol hc low env debit other hi
    (lawUA z opponent) loss top

#print axioms witnessed_point2752_36cRecordsUAC_fixed

section Run
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches service engine programs)
open Strong2754.JointServices.KeptNet (candidateRun runDomain refreshedTrial top_fixed)
open Strong2754.JointServices (observedWin)
variable {J : Type} [Fintype J] [DecidableEq J]
    (sites : SecretKey → Experiment.Placement ↥(runDomain z opponent) J)

theorem witnessed_point2752_36cRecordsUA_run (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (failUA z opponent k) (x k) (a k) ((observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) k) (raw k) (b k) h)
    (debit : ∀ k, usable (failUA z opponent k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (failUA z opponent k) → (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (Experiment.original (runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cRecordsUA_fixed z opponent ξ p Q x a (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) gap raw b _
    A D total hd hm hr hh c hcol hc low env debit other hi loss
    (top_fixed z opponent sites Q okRun)

#print axioms witnessed_point2752_36cRecordsUA_run

theorem witnessed_point2752_36cRecordsUAC_run (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataC k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSC A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSC A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSC A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (failUA z opponent k) (x k) (a k) ((observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) k) (raw k) (b k) h)
    (debit : ∀ k, usable (failUA z opponent k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (failUA z opponent k) → (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (Experiment.original (runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cRecordsUAC_fixed z opponent ξ p Q x a (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) gap raw b _
    A D total hd hm hr hh c hcol hc low env debit other hi loss
    (top_fixed z opponent sites Q okRun)

#print axioms witnessed_point2752_36cRecordsUAC_run
end Run
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
