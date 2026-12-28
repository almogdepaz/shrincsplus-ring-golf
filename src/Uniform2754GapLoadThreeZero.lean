import Uniform2754OutsideTripleResidualGuard
import Uniform2754OutsideTripleInteriorCell

/-! The gap occurrence costs nothing at loads below four on an interior row,
so the top-side `outsideGap`, which starts at load 3, equals the same sum
started at load 4, the range of the gap ledger `gapRows`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- Loads 1 to 3: the gap part of an interior row is zero. -/
theorem gapLowZero {j : Fin 44} (h : inRange j) (k : Fin 3) {n : ℕ} (hn : n < 4) :
    occurrenceCost (gapAt j.val) k n = 0 := by
  have tiny := Repair.interiorTiny (t := j.val) (n := n) (h.2.trans (by decide)) hn k
  rw [restSplit, minorZero _ _ k hn, longZero j h _ k (by omega), zero_add, zero_add] at tiny
  exact le_antisymm tiny (paidNonneg _ _ _)

/-- The load-3 term of the gap. -/
theorem gapLoadThreeZero {j : Fin 44} (h : inRange j) (k : Fin 3) :
    occurrenceCost (gapAt j.val) k 3 = 0 :=
  gapLowZero h k (by decide)

theorem insideGapFour (j : Fin 44) : insideRow gapAt 3 j = insideRow gapAt 4 j := by
  funext k i
  unfold insideRow
  by_cases h : inRange j
  · by_cases lo : 4 ≤ i.val+1
    · simp only [h, lo, true_and, if_true, show 3 ≤ i.val+1 by omega]
    rw [if_neg (fun e : inRange j ∧ 4 ≤ i.val+1 => lo e.2)]
    split
    · exact gapLowZero h k (by omega)
    · rfl
  simp [h]

/-- `outsideGap` over loads 4 to 28. -/
theorem outsideGapFour : outsideGap = ∑ j : Fin 44, tableCost (insideRow gapAt 4 j) := by
  unfold outsideGap
  simp_rw [insideGapFour]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
