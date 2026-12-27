import Uniform2752FinalPTail
import Uniform2752FinalPMeanOK4
import Uniform2752FinalPWindow
import Uniform2752FinalPHeaderWindows

/-!
# The trial bound from the excess and mean columns (obligations item 14, algebra part)

Transcribes `docs/reduction/Uniform2754WorkerThreeTrial.md`: §3 (marginals, excess and pairs on
one tape) and the additions of §4 (header and high), giving equation (2):

    E[trial.tape.mx] ≤ c + (18910 r + 1970 r²)/(10^6 · 2^127).

* `ordinaryTrial` (§3): for any scan point `P` in `InScanH H P` and any replay of the ordinary
  scores on a row `(w, r)` of `AllRows.rows`,
  `E max(c, Σ liftScore/2^127) ≤ c + r L/(U G) + r² Pm/(U G)`, with
  `Pm = (1+1/U) M²/(2 c G U)`. It combines `meanok_pointwise` (with `hV_ok`), `tail_bound`
  (excess `L`) and `combine_C` (mean `M`, ordered pairs).
* `trialMean` (§4): at a `Window` for `P`, the header (`hF` with bound `z`) and the high column
  (`HighLaw.aggregate`, `Charges.total`, with `Hh`) are added through the window's `point`, giving
  `E mx ≤ c + (r L + U z + r² (Pm + Hh))/(U G)`.
* `trialMean_point2752` (equation (2)): at `point2752`, with `hF_point2752`, `L = 18903`,
  `M = 40000` and `Hh = 1150`.

Here `U = 10^6`, `G = 2^127`, `c = Alt131.c` and `base = c G` (`base_eq`). The three
hypotheses are the three lines of (1) in the note, written with `ratio P` (which is `s` at
`point2752`):
- `hL : g.sumFee (p ↦ p.value (v ↦ max 0 (ratio P v − base))) ≤ L/U`;
- `hM : ratio P · g.sumFee linearFee ≤ M/U`;
- `hH : ratio P · (c.pooledCost + 2/10^16) ≤ Hh/U`.

Joint satisfiability: they are the premises of `tail_bound`, `meanOK3_D` and `Window.bound`'s
`high` on the same grid and charges, and they hold for any `L, M, Hh` at least the respective
left sides (for instance the values themselves). `InScanH 5713 point2752` is `point2752_inScan`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_inScan)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-- The pair price of the mean column. -/
def pairPrice (M : ℚ) : ℚ := (1+1/10^6) * M^2 / (2*(Alt131.c*2^127)*10^6)

/-- §3 of the note: the ordinary part of (2). -/
theorem ordinaryTrial {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {H : ℕ}
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : External.Final2754P.Interval.InScanH H P)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask (Fin 512)) (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (g : Load.Grid B) (localLaw : Load.TableLaw g) (μ : Law I) (x : Place → I → ℚ)
    (nn : ∀ j i, 0 ≤ x j i) (ordinary : Draw2754P.replay P localLaw w ν m μ x t) (L M : ℚ)
    (hL : g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio P * v - Short2755.Primary.base))) ≤ L/10^6)
    (hM : Draw2754P.ratio P * g.sumFee Load.linearFee ≤ M/10^6) :
    μ.ev (fun i => max Alt131.c ((∑ j, liftScore x P j i) / 2^127)) ≤
      Alt131.c + r*L/(10^6*2^127) + r^2 * pairPrice M / (10^6*2^127) := by
  have hr : 0 ≤ r := zero_le_one.trans (windowRows w r h).1
  have hc := c_pos
  have pw (i : I) : max Alt131.c ((∑ j, liftScore x P j i) / 2^127) ≤
      Alt131.c + (∑ j, max 0 (Draw2754P.ratio P * x j i - Short2755.Primary.base)) / 2^127 +
        ((sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
          ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c) := by
    have e := External.Final2754P.meanok_pointwise univ (fun j => liftScore x P j i)
      (fun j => Moment.lit (cutoff P) (liftScore x P) j i) Alt131.c (2^127) hc (by positivity)
      (fun j _ => mul_nonneg (ratio_pos P).le (nn j i)) (fun j _ => hV_ok P hK x i j)
    rw [base_eq]
    exact e
  have tail := tail_bound P w r h hr ν m t g localLaw μ x ordinary L base_nonneg hL
  have pair := combine_C P w r h ν m t g localLaw μ x nn ordinary M hM
  calc μ.ev (fun i => max Alt131.c ((∑ j, liftScore x P j i) / 2^127))
      ≤ μ.ev (fun i => Alt131.c +
          (∑ j, max 0 (Draw2754P.ratio P * x j i - Short2755.Primary.base)) / 2^127 +
          ((sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
            ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c)) :=
        RootGame.mono μ pw
    _ = Alt131.c + μ.ev (fun i => ∑ j, max 0 (Draw2754P.ratio P * x j i - Short2755.Primary.base))
          / 2^127 +
        μ.ev (fun i => ((sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
          ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c)) := by
        rw [RootGame.add, RootGame.add, RootGame.const, RootGame.div]
    _ ≤ Alt131.c + r*(L/10^6) / 2^127 + r^2 * pairPrice M / (10^6*2^127) := by
        refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right tail (by norm_num : (0:ℚ) ≤ 2^127))) ?_
        unfold pairPrice
        exact pair
    _ = _ := by ring

/-- §4 of the note: the header and high additions at a window. -/
theorem trialMean {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {H : ℕ} {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : External.Final2754P.Interval.InScanH H P)
    (u : Window P B I K q p) (L M Hh z : ℚ)
    (hL : u.g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio P * v - Short2755.Primary.base))) ≤ L/10^6)
    (hM : Draw2754P.ratio P * u.g.sumFee Load.linearFee ≤ M/10^6)
    (hH : Draw2754P.ratio P * (u.c.pooledCost + 2/10^16) ≤ Hh/10^6)
    (hz : u.trial.tape.ev (sumAt u.e) ≤ z/10^6) :
    u.trial.tape.ev u.trial.tape.mx ≤
      Alt131.c + (u.rate*L + z + u.rate^2*(pairPrice M + Hh)) / (10^6*2^127) := by
  have h1 := (windowRows u.row u.rate u.entry).1
  have hr : 0 ≤ u.rate := zero_le_one.trans h1
  have hw : u.row ∈ tightTable := by
    change u.row ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(u.row,u.rate), u.entry, rfl⟩
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have rep : u.big.Replay u.row u.ν u.m old u.trial.tape.toLaw u.y := by
    have e : ∀ k, conditionalDraw P (u.m k) (u.carry k) = Load.conditionalDraw (u.m k) (old k) :=
      fun k => same_draw P (u.m k) (u.carry k) (old k)
    intro j
    have hj := u.large j
    simp only [e] at hj
    exact hj
  have ord := ordinaryTrial P hK u.row u.rate u.entry u.ν u.m u.carry u.g u.localLaw
    u.trial.tape.toLaw u.x u.nn u.ordinary L M hL hM
  have high : u.trial.tape.toLaw.ev (sumAt (liftScore u.y P)) ≤ u.rate^2 * (Hh/10^6) := by
    have agg := (u.big.aggregate u.row u.ν u.m old _ _ rep).trans
      (u.c.total u.row u.rate u.entry hw u.ν u.m)
    have rp := (ratio_pos P).le
    have r2 : 1 ≤ u.rate^2 := by nlinarith
    rw [sum_scale]
    calc ratio P * u.trial.tape.toLaw.ev (sumAt u.y)
        ≤ ratio P * (u.rate*u.rate*u.c.pooledCost + 2/10^16) := mul_le_mul_of_nonneg_left agg rp
      _ ≤ ratio P * (u.rate^2 * (u.c.pooledCost + 2/10^16)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [r2]) rp
      _ = u.rate^2 * (ratio P * (u.c.pooledCost + 2/10^16)) := by ring
      _ ≤ u.rate^2 * (Hh/10^6) := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
  have pt := RootGame.mono u.trial.tape.toLaw u.point
  change u.trial.tape.toLaw.ev u.trial.tape.mx ≤ _
  refine pt.trans ?_
  rw [RootGame.add, RootGame.div, RootGame.add]
  change _ + (_ + u.trial.tape.ev (sumAt u.e)) / 2^127 ≤ _
  have hsum : (∑ j, liftScore u.x P j ·) = sumAt (liftScore u.x P) := rfl
  calc _ ≤ (Alt131.c + u.rate*L/(10^6*2^127) + u.rate^2 * pairPrice M / (10^6*2^127)) +
        (u.rate^2 * (Hh/10^6) + z/10^6) / 2^127 := by
        refine add_le_add ?_ (div_le_div_of_nonneg_right (add_le_add high hz) (by positivity))
        exact ord
    _ = _ := by ring

/-- Equation (2) of the note at `point2752`. -/
theorem trialMean_point2752 {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (u : Window point2752 B I K q p)
    (hL : u.g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio point2752 * v - Short2755.Primary.base))) ≤ 18903/10^6)
    (hM : Draw2754P.ratio point2752 * u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (hH : Draw2754P.ratio point2752 * (u.c.pooledCost + 2/10^16) ≤ 1150/10^6) :
    u.trial.tape.ev u.trial.tape.mx ≤
      Alt131.c + (18910*u.rate + 1970*u.rate^2) / (10^6*2^127) := by
  have h1 := (windowRows u.row u.rate u.entry).1
  have hz : u.trial.tape.ev (sumAt u.e) ≤ 1/10^6 := by
    refine (hF_point2752 u u.e u.hdr).trans ?_
    norm_num
  have b := trialMean point2752 point2752_inScan u 18903 40000 1150 1 hL hM hH hz
  refine b.trans ?_
  have pp : pairPrice 40000 ≤ 820 := by
    unfold pairPrice Alt131.c
    norm_num [Alt131.A]
  have : u.rate*18903 + 1 + u.rate^2*(pairPrice 40000 + 1150) ≤ 18910*u.rate + 1970*u.rate^2 := by
    nlinarith [mul_le_mul_of_nonneg_left pp (sq_nonneg u.rate), h1]
  have hG : (0:ℚ) < 10^6*2^127 := by positivity
  linarith [div_le_div_of_nonneg_right this hG.le]

#print axioms ordinaryTrial
#print axioms trialMean
#print axioms trialMean_point2752

end
end Short2755.Primary.RootGame.Alias29.Draw2754P
