import Uniform2752FinalPFundedOffPoint36

/-!
# The trial bound fits the funded amount on all nine rows (item 14, Trial §4)

Transcribes the last step of §4 of `docs/reduction/Uniform2754WorkerThreeTrial.md`: on every row
`(w, r)` of `AllRows.rows`, the trial bound (2) (`trialMean_point2752` in
`Uniform2752FinalPOrdinaryTrial`) is at most the funded amount of `validAtOff_point2752_36`:

    (18910 r + 1970 r²)/10^6 ≤ availableOff point2752 (Dpt w) (Fpt36 w) 19573 21150 1150 40000 w r.

* `trialRow_G` … `trialRow_O`: the nine rows as closed literals in `availG`, by `decide +kernel`.
  The note's argument (pool alone on G–K, the shift on L–O) is what the kernel checks.
* `trial_le_available`: the same through `availableOff_pointG`, for every `(w, r) ∈ AllRows.rows`.
* `trial_funded`: so a bound `E ≤ c + (18910 r + 1970 r²)/(10^6·2^127)` gives the `mean` hypothesis
  of `funded2754Off` at `validAtOff_point2752_36`.

Named hypotheses: none, apart from `trial_funded`'s premise, which is the conclusion of
`trialMean_point2752`. Joint satisfiability: the row theorems are closed literals.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointG
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem trialRow_G :
    (18910 * (1 : ℚ) + 1970 * (1)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (953/1000) (36/100) tightG (1) := by
  unfold availG
  decide +kernel

theorem trialRow_H :
    (18910 * (1011/1000 : ℚ) + 1970 * (1011/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (95/100) (36/100) tightH (1011/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_I :
    (18910 * (1035/1000 : ℚ) + 1970 * (1035/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (956/1000) (36/100) tightI (1035/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_J :
    (18910 * (1093/1000 : ℚ) + 1970 * (1093/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (973/1000) (36/100) tightJ (1093/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_K :
    (18910 * (1222/1000 : ℚ) + 1970 * (1222/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (944/1000) (36/100) tightK (1222/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_L :
    (18910 * (1464/1000 : ℚ) + 1970 * (1464/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (cutoff5713) (36/100) tightL (1464/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_M :
    (18910 * (1884/1000 : ℚ) + 1970 * (1884/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (cutoff5713) (36/100) tightM (1884/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_N :
    (18910 * (2425/1000 : ℚ) + 1970 * (2425/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (cutoff5713) (36/100) tightN (2425/1000) := by
  unfold availG
  decide +kernel

theorem trialRow_O :
    (18910 * (3114/1000 : ℚ) + 1970 * (3114/1000)^2) / 10^6 ≤
      availG 21150 1150 40000 19573 (cutoff5713) (36/100) tightO (3114/1000) := by
  unfold availG
  decide +kernel

theorem trial_le_available (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    (18910 * r + 1970 * r^2) / 10^6 ≤
      Alias29.Draw2754P.availableOff point2752 (Dpt w) (Fpt36 w) 19573 21150 1150 40000 w r := by
  rw [availableOff_pointG, Fpt36_eq]
  simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Dpt_G]; exact trialRow_G
  · rw [Dpt_H]; exact trialRow_H
  · rw [Dpt_I]; exact trialRow_I
  · rw [Dpt_J]; exact trialRow_J
  · rw [Dpt_K]; exact trialRow_K
  · rw [Dpt_L]; exact trialRow_L
  · rw [Dpt_M]; exact trialRow_M
  · rw [Dpt_N]; exact trialRow_N
  · rw [Dpt_O]; exact trialRow_O

/-- The `mean` hypothesis of `funded2754Off` from the trial bound (2). -/
theorem trial_funded (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (E c : ℚ)
    (hE : E ≤ c + (18910 * r + 1970 * r^2) / (10^6 * 2^127)) :
    E ≤ c + Alias29.Draw2754P.availableOff point2752 (Dpt w) (Fpt36 w) 19573 21150 1150 40000 w r
      / 2^127 := by
  have k := trial_le_available w r h
  have e : (18910 * r + 1970 * r^2) / (10^6 * 2^127) = (18910 * r + 1970 * r^2) / 10^6 / 2^127 := by
    rw [div_div]
  rw [e] at hE
  linarith [div_le_div_of_nonneg_right k (by norm_num : (0:ℚ) ≤ 2^127)]

#print axioms trialRow_G
#print axioms trialRow_H
#print axioms trialRow_I
#print axioms trialRow_J
#print axioms trialRow_K
#print axioms trialRow_L
#print axioms trialRow_M
#print axioms trialRow_N
#print axioms trialRow_O
#print axioms trial_le_available
#print axioms trial_funded

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
