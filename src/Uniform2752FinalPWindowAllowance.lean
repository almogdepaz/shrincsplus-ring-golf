import Uniform2752FinalPWindowFunded
import Uniform2752FinalPWindowBoundOffsetATrue

/-!
# Trial (3): every funded window pays within `allowanceAt q` (item 14)

The last step of §4 of `docs/reduction/Uniform2754WorkerThreeTrial.md`: from
`loaded q p ≤ q/2^127` (`window_funded`, Uniform2752FinalPWindowFunded), and since
`q ≥ 380688 ≥ 100`, `ceilingIff` gives `p ≤ ceiling q = allowanceAt q`, as in
`Window.boundOffAT`. This is the note's (3):

    p ≤ allowanceAt q.

`window_allowance` takes a `Window point2752` with the three column bounds (1) of the note
(excess ≤ 18903, scaled mean ≤ 40000, high ≤ 1150, all in μG) and `q ≥ 380688`. Unlike
`Window.boundOffAT`, it needs no `cellDiag`/`diagL` column, no reserve `R` and no `hF`; the
trial bound (2) replaces them.

Named hypotheses: `hL`, `hM`, `hH`, `low`, exactly those of `window_funded`. Joint
satisfiability: they are exactly that theorem's hypotheses, with nothing added.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section

theorem window_allowance {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (u : Window point2752 B I K q p)
    (hL : u.g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio point2752 * v - Short2755.Primary.base))) ≤ 18903/10^6)
    (hM : Draw2754P.ratio point2752 * u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (hH : Draw2754P.ratio point2752 * (u.c.pooledCost + 2/10^16) ≤ 1150/10^6)
    (low : 380688 ≤ q) :
    p ≤ _root_.Short2755.Primary.RootGame.CellChoice.Build.allowanceAt q := by
  rw [_root_.Short2755.Primary.RootGame.CellChoice.Build.allowanceAt, if_pos (by omega : 100 ≤ q)]
  exact (_root_.Short2755.Primary.RootGame.CellChoice.Prefix.ceilingIff _ _).mpr
    (window_funded u hL hM hH low)

#print axioms window_allowance

end
end Short2755.Primary.RootGame.Alias29.Draw2754P
