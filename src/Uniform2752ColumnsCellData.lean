import Uniform2752FinalPProductScalarAllV2
import Uniform2752QuietCellBankAll
import Uniform2752ColumnsScalarCell
/-!
# Columns' cell data at every cell (A = ∅)

`chosen k i`: the 33 retained Product cells (width 16 at loads 9..27, width 32 at loads 12..25).
`chosen_guard`: on them `productGuard k i = bankG (i.val+1)` (projections of `cell_guards_bank`),
so `chosenModel` is `modelRecurV2_bank` with `productOffersOK`: the guard premise is discharged.
`RootCost k i`: the physical root comparison of Columns §3 (`j.val < 8`, `r ≤ 48`), OPEN.
`columnsD rc`: `productCellDataCV2` on the chosen cells, `scalarCell` (Columns §2, no open input)
on the other 51.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The 33 retained Product cells. -/
def chosen (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)

theorem chosen_not_aligned {k : Fin 3} {i : Fin 28} (h : chosen k i) : (k, i) ∉ alignedCells := by
  rw [not_mem_alignedCells_iff]; unfold isProductCell; unfold chosen at h; omega

theorem chosen_guard {k : Fin 3} {i : Fin 28} (h : chosen k i) :
    productGuard k i = bankG (i.val + 1) := by
  obtain ⟨g7_16, g8_16, g9_16, g9_32, g10_16, g10_32, g11_16, g11_32, g12_16, g12_32, g13_16, g13_32, g14_16, g14_32, g15_16, g15_32, g16_16, g16_32, g17_16, g17_32, g18_16, g18_32, g19_16, g19_32, g20_16, g20_32, g21_16, g21_32, g22_16, g22_32, g23_16, g23_32, g24_16, g24_32, g25_16, g25_32, g26_16, g26_32, g27_16⟩ := cell_guards_bank
  obtain ⟨k, hk⟩ := k
  obtain ⟨i, hi⟩ := i
  unfold chosen at h
  simp only at h
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · interval_cases i
    · exact g9_16
    · exact g10_16
    · exact g11_16
    · exact g12_16
    · exact g13_16
    · exact g14_16
    · exact g15_16
    · exact g16_16
    · exact g17_16
    · exact g18_16
    · exact g19_16
    · exact g20_16
    · exact g21_16
    · exact g22_16
    · exact g23_16
    · exact g24_16
    · exact g25_16
    · exact g26_16
    · exact g27_16
  · interval_cases i
    · exact g12_32
    · exact g13_32
    · exact g14_32
    · exact g15_32
    · exact g16_32
    · exact g17_32
    · exact g18_32
    · exact g19_32
    · exact g20_32
    · exact g21_32
    · exact g22_32
    · exact g23_32
    · exact g24_32
    · exact g25_32

/-- Columns §3's open input at a Product cell: the physical root comparison. -/
def RootCost (k : Fin 3) (i : Fin 28) : Prop :=
  ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
    Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
      (Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤
      Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
        CstPhysV2 k (i.val + 1) (productExactOffers k i) 0 (CellCommon.rsRoot j) r)

theorem chosenModel {k : Fin 3} {i : Fin 28} (h : chosen k i) :
    Model (i.val + 1) (roundOffers (productExactOffers k i))
      (productGuard k i) (CstPhysV2 k (i.val + 1) (productExactOffers k i)) := by
  rw [chosen_guard h]
  exact modelRecurV2_bank k (i.val + 1) (productExactOffers k i)
    (productOffersOK k i (chosen_not_aligned h))

/-- Columns' cell data with A = ∅. -/
def columnsD (rc : ∀ k i, chosen k i → RootCost k i) :
    ∀ k i, (k, i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataC k i := fun k i _ =>
  if h : chosen k i then productCellDataCV2 k i (chosen_not_aligned h) (chosenModel h) (rc k i h)
  else Reentry.ScalarCell.scalarCell k i

#print axioms chosen_guard
#print axioms chosenModel
#print axioms columnsD
end
end Uniform2754.ChainDetailed.Product.Columns
