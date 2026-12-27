import Uniform2752ReceiptSum

/-!
# Items 6 and 8 on the direct route: the receipt from one joint bound

Transcribes "The short argument for the writer" of `docs/reduction/Uniform2754WorkerThreeLow.md`.
`ReceiptCut` takes three separate fields `Y`, `C`, `G` (triple, other, gap). The note bounds
only their sum, at the fixed witnesses

    X = exactRows,   (Y, C, G) = (totalCost tripleRows, totalCost otherRows, totalCost gapRows),

where the three fields hold by reflexivity and `splitTotal` gives `Y + C + G = totalCost X`.
So no separate stop, prefix or tail bill is needed on this route.

* `joint_split`: `totalCost exactRows ≤ J` gives `Y + C + G ≤ J` at those witnesses.
* `cut_of_joint`: `ReceiptCut` at those witnesses, from `table`, `late` and `large`.
* `small_joint`: `10^6 · smallBill deepRate ≤ F + 0.123 + J + E + 9.199`.
* `receipt_sum_joint`: `receipt_sum` (Uniform2752ReceiptSum) with its `hY` discharged by the
  joint bound at `J = 2132570680/2^20`.

Named hypotheses: `hJ : totalCost exactRows ≤ J` (the joint interior bound, Interior §§2–7,
unrefereed paper), and the table, late and large bounds and `receipt_sum`'s other numeric inputs,
all as before. Joint satisfiability: each is a single upper bound on a fixed quantity, so taking
every bound equal to its quantity satisfies all of them together. The numeric claims are the
note's unrefereed inputs; this module proves none of them.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum
open scoped Classical
noncomputable section

theorem joint_split {J : ℚ} (hJ : totalCost exactRows ≤ J) :
    totalCost tripleRows + totalCost otherRows + totalCost gapRows ≤ J := by
  rw [← splitTotal]
  exact hJ

theorem cut_of_joint {guide : Guide} {F E D : ℚ}
    (table : 10^6 * tableCost (posted (netComputed guide) 26) ≤ F)
    (late : Edge.late * 10^6 ≤ E)
    (large : 10^6 * largeBill (during deepRate) ≤ D) :
    ReceiptCut guide F (totalCost tripleRows) (totalCost otherRows) (totalCost gapRows) E D :=
  ⟨table, le_rfl, le_rfl, le_rfl, late, large⟩

theorem small_joint {guide : Guide} {F E J : ℚ}
    (table : 10^6 * tableCost (posted (netComputed guide) 26) ≤ F)
    (late : Edge.late * 10^6 ≤ E) (hJ : totalCost exactRows ≤ J) :
    10^6 * smallBill deepRate ≤ F + 123/1000 + J + E + 9199/1000 := by
  have s := (cut_of_joint (guide := guide) table late
    (le_refl (10^6 * largeBill (during deepRate)))).small
  linarith [joint_split hJ]

theorem receipt_sum_joint {E D V H fee SM F : ℚ}
    (hF : F ≤ 1069202906/10^6) (hJ : totalCost exactRows ≤ 2132570680/2^20) (hE : E ≤ 1144)
    (hD : D ≤ 520025277/2^20) (hV : V ≤ 109) (hH : H ≤ 168)
    (hfee : fee ≤ 9578744634129/10^9) (hSM : SM ≤ 27936335913419/10^9) :
    let ℓ := receiptTotal F (totalCost tripleRows) (totalCost otherRows) (totalCost gapRows) E
    ℓ ≤ 4256302791438/10^9 ∧ M1 ℓ ≤ 9711805207765/10^9 ∧
      highPrice V D H ≤ 1090 ∧ SM + M1 ℓ ≤ 40000 ∧ fee + M1 ℓ + reserveR ≤ 19573 ∧
      fee + M1 ℓ + reserveR + highPrice V D H ≤ 20663 ∧ highPrice V D H ≤ 1150 :=
  receipt_sum hF (joint_split hJ) hE hD hV hH hfee hSM

#print axioms joint_split
#print axioms cut_of_joint
#print axioms small_joint
#print axioms receipt_sum_joint

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
