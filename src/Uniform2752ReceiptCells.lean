import Uniform2752FinalPPinnedCells
import Uniform2752ReceiptSum

/-!
# The receipt totals in the per-cell form (ReceiptSum note, Cells form)

`witnessed_point2752_36cCells` (Uniform2752FinalPTopPoint36Cells) takes per-cell tables
`qMean`, `qFee` with
* `cellMean : ∀ k i, tableRead Load.linearFee k i ≤ qMean k i`,
* `cellFee  : ∀ k i, tableRead Load.directFee k i ≤ qFee k i`,
* `hm : ratio point2752 · tableCost qMean ≤ 40000/10^6`,
* `hr : ratio point2752 · tableCost qFee + 30980811/151000000000000 ≤ a/10^6`.

The totals of `docs/reduction/Uniform2754WorkerThreeReceiptSum.md` have the shape
"mean = grid + M1" (`mean_point2752` / `regular_point2752` of Uniform2752FinalPPinnedBounds):
`SM + M1 ℓ ≤ 40000` and `fee + M1 ℓ + R ≤ 19573` (`receipt_sum`, in μG). This module absorbs
M1 into the per-cell form explicitly:

    qMean k i := m k i + gMean k i,    qFee k i := m k i + gFee k i,

where `m` is the common receipt rate (the M1 part of each cell) and `gMean`, `gFee` the grid
parts. `tablePlus` splits `tableCost qMean = tableCost m + tableCost gMean`, so the note's totals
discharge `hm` and `hr` at `a = 19573`.

* `ratio_2752`: `ratio point2752 = 5713/4002`.
* `cells_of_split`: from the four scaled totals (`m` at most M1, the grid parts at most `SM` and
  `fee`) and `SM + M1 ≤ 40000`, `fee + M1 + R ≤ a`, it gives `hm` and `hr` for `qMean`, `qFee`.
* `receipt_cells`: the same with the totals discharged by `receipt_sum`. Conclusions: `cellMean`,
  `cellFee`, `hm`, `hr` at `a = 19573`, all four in the exact form the Cells theorem takes.

Named hypotheses, unrefereed and all from the note or its generators:
* `splitMean`, `splitFee`: per-cell, the actual table read is at most the receipt part plus the
  grid part. This is where the repaired-rate definitions (behind `F`) and the LateProjection
  term `E` enter. They stay named, as the referee asked.
* `hm1 : 10^6 · s · tableCost m ≤ M1 ℓ`: the receipt part is paid by M1 at the receipt total
  `ℓ = receiptTotal F Y C G E`.
* `hgM : 10^6 · s · tableCost gMean ≤ SM` and `hgF : 10^6 · s · tableCost gFee ≤ fee`: the grid
  ceilings.
* The eight inputs of `receipt_sum` (`hF hY hE hD hV hH hfee hSM`). `hD`, `hV`, `hH` are not used
  for these two conclusions, so `receipt_cells` takes only the five it needs.

Joint satisfiability: the split hypotheses hold for `gMean = gFee = 0` and
`m k i := max (tableRead linearFee k i) (tableRead directFee k i)`. The remaining hypotheses are
then the note's numeric claims (the receipt part fits M1, the grid parts fit their ceilings, and
the ceilings of `receipt_sum`). They are unrefereed, and this module does not prove them; it
adds nothing beyond them.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open Ordinary2754.Triple.Repair.Lag.Physical (reserveR receipt_sum)
noncomputable section

theorem ratio_2752 : Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Draw2754P.ratio
  rw [point2752_K]
  norm_num

/-- `hm` and `hr` of the Cells form from a split `q = m + g` and the receipt-shaped totals. -/
theorem cells_of_split (m gMean gFee : Rates) {M1v SM fee a : ℚ}
    (hm1 : 10^6 * (5713/4002) * tableCost m ≤ M1v)
    (hgM : 10^6 * (5713/4002) * tableCost gMean ≤ SM)
    (hgF : 10^6 * (5713/4002) * tableCost gFee ≤ fee)
    (mean : SM + M1v ≤ 40000) (regular : fee + M1v + reserveR ≤ a) :
    Draw2754P.ratio point2752 * tableCost (fun k i => m k i + gMean k i) ≤ 40000/10^6 ∧
      Draw2754P.ratio point2752 * tableCost (fun k i => m k i + gFee k i) +
        (30980811/151000000000000 : ℚ) ≤ a/10^6 := by
  rw [tablePlus, tablePlus, ratio_2752]
  unfold reserveR at regular
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith

theorem receipt_cells (m gMean gFee : Rates) {F Y C G E fee SM : ℚ}
    (splitMean : ∀ k i, tableRead Load.linearFee k i ≤ m k i + gMean k i)
    (splitFee : ∀ k i, tableRead Load.directFee k i ≤ m k i + gFee k i)
    (hm1 : 10^6 * (5713/4002) * tableCost m ≤
      Ordinary2754.Triple.Repair.Lag.Physical.M1 (Ordinary2754.Triple.Repair.Lag.Physical.receiptTotal F Y C G E))
    (hgM : 10^6 * (5713/4002) * tableCost gMean ≤ SM)
    (hgF : 10^6 * (5713/4002) * tableCost gFee ≤ fee)
    (hF : F ≤ 1069202906/10^6) (hY : Y + C + G ≤ 2132570680/2^20) (hE : E ≤ 1144)
    (hfee : fee ≤ 9578744634129/10^9) (hSM : SM ≤ 27936335913419/10^9) :
    (∀ k i, tableRead Load.linearFee k i ≤ (fun k i => m k i + gMean k i) k i) ∧
      (∀ k i, tableRead Load.directFee k i ≤ (fun k i => m k i + gFee k i) k i) ∧
      Draw2754P.ratio point2752 * tableCost (fun k i => m k i + gMean k i) ≤ 40000/10^6 ∧
      Draw2754P.ratio point2752 * tableCost (fun k i => m k i + gFee k i) +
        (30980811/151000000000000 : ℚ) ≤ 19573/10^6 := by
  obtain ⟨-, -, -, mean, regular, -, -⟩ :=
    receipt_sum (D := 0) (V := 0) (H := 0) hF hY hE (by norm_num) (by norm_num) (by norm_num) hfee hSM
  exact ⟨splitMean, splitFee, cells_of_split m gMean gFee hm1 hgM hgF mean regular⟩

#print axioms ratio_2752
#print axioms cells_of_split
#print axioms receipt_cells

end
end Short2755.Primary.RootGame.Alias29.Reentry
