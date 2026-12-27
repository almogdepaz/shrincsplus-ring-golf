import Uniform2752FinalPOrdinaryTrial
import Uniform2752FinalPTrialFunded

/-!
# One window, funded (item 14, Trial §4, chained)

Chains the three steps of §4 of `docs/reduction/Uniform2754WorkerThreeTrial.md` into one
statement:
1. `trialMean_point2752`: the trial bound (2);
2. `trial_funded`: (2) is within the funded amount of `validAtOff_point2752_36` on every row;
3. `funded2754Off`: hence `loaded q p ≤ q/2^127`.

`window_funded`: for a `Window point2752` with the three column bounds (excess ≤ 18903,
scaled mean ≤ 40000, high ≤ 1150, all in μG) and `q ≥ 380688`, `loaded q p ≤ q·(1/2^127)`. The
window supplies the row, its membership in `AllRows.rows`, the edge case, `early` and `pay`.

Named hypotheses: the three column bounds `hL`, `hM`, `hH` (those of `trialMean_point2752`) and
`low : 380688 ≤ q` (that of `funded2754Off`). Joint satisfiability: they are exactly the
hypotheses of those two theorems, with nothing added.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section

theorem window_funded {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (u : Window point2752 B I K q p)
    (hL : u.g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio point2752 * v - Short2755.Primary.base))) ≤ 18903/10^6)
    (hM : Draw2754P.ratio point2752 * u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (hH : Draw2754P.ratio point2752 * (u.c.pooledCost + 2/10^16) ≤ 1150/10^6)
    (low : 380688 ≤ q) :
    _root_.Short2755.Primary.RootGame.CellChoice.Prefix.loaded q p ≤ q * (1/2^127) :=
  _root_.Short2755.Primary.RootGame.CellChoice.PrefixP.funded2754Off point2752 FundedOffPoint.Dpt FundedOffPoint.Fpt36
    19573 21150 1150 40000 FundedOffPoint.validAtOff_point2752_36 u.trial u.row u.rate u.entry low
    u.edge
    (FundedOffPoint.trial_funded u.row u.rate u.entry _ _ (trialMean_point2752 u hL hM hH))
    u.early p u.pay

#print axioms window_funded

end
end Short2755.Primary.RootGame.Alias29.Draw2754P
