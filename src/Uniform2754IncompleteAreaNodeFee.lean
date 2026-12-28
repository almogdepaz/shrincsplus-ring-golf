import Uniform2754IncompleteAreaBonus
import Uniform2754IncompleteAreaLabelCap
/-!
The layer fee of an area side at the node `e = 8`.

`capFee` is `layerFee` with the label price `labelPrice R r i` replaced by its cap `2^i - 1`
(`labelCap`).  It does not depend on the root `r`, so the integer coefficients `I` and `E` of one
area side, checked against `capFee` once, serve every required root (`capIE`): this is the
hypothesis of `areaPrices` for every `r ≠ 1` at the terminal grid.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
variable {q t L : ℕ}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

/-- The layer fee with the label price at its cap `2^i - 1`. -/
def capFee (base p x : ℚ) (h i mult : ℕ) : ℚ :=
  let d := (base^(mult * (size (h-i-1)).toNat) - 1) * (1+x*(2^i-1))
  d / (1+p*d)

theorem feeMono {p d₁ d₂ : ℚ} (hp : 0 ≤ p) (h0 : 0 ≤ d₁) (le : d₁ ≤ d₂) :
    d₁ / (1+p*d₁) ≤ d₂ / (1+p*d₂) := by
  have a : 0 < 1+p*d₁ := by positivity
  have b : 0 < 1+p*d₂ := by nlinarith
  rw [div_le_div_iff₀ a b]
  nlinarith

theorem layerCap {h : ℕ} (v : Tilt q t h L) {r : ℕ} (hr : r ≠ 1) {p x : ℚ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    (i mult : ℕ) : layerFee (L:=L) v Terminal.grid r p x i mult ≤ capFee v.base p x h i mult := by
  unfold layerFee capFee
  dsimp only
  have A : 0 ≤ v.base^(mult * (size (h-i-1)).toNat) - 1 :=
    sub_nonneg.mpr (one_le_pow₀ v.positive)
  have lp : 0 ≤ labelPrice Terminal.grid r i := by
    unfold labelPrice
    exact NNRat.coe_nonneg _
  have cap := labelCap hr i
  apply feeMono hp (mul_nonneg A (by positivity))
  apply mul_le_mul_of_nonneg_left _ A
  have := mul_le_mul_of_nonneg_left cap hx
  linarith

/-- Coefficients checked against `capFee` satisfy the price hypotheses of `areaPrices` at every
root but `1`. -/
theorem capIE {h : ℕ} (v : Tilt q t h L) {r : ℕ} (hr : r ≠ 1) {P Q : ℕ} {x : ℚ} (hx : 0 ≤ x)
    {I E : ℕ → ℕ → ℕ}
    (hI : ∀ j < 11, ∀ i < h, capFee v.base ((P:ℚ)/1000) x h i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q)
    (hE : ∀ j < 11, ∀ i < h, capFee v.base ((P:ℚ)/1000) x h i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q) :
    (∀ j < 11, ∀ i < h,
      layerFee (L:=L) v Terminal.grid r ((P:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q) ∧
    (∀ j < 11, ∀ i < h,
      layerFee (L:=L) v Terminal.grid r ((P:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q) := by
  have hp : (0:ℚ) ≤ (P:ℚ)/1000 := by positivity
  constructor
  · intro j hj i hi
    exact (div_le_div_of_nonneg_right (layerCap v hr hp hx i 2) (by positivity)).trans (hI j hj i hi)
  · intro j hj i hi
    exact (div_le_div_of_nonneg_right (layerCap v hr hp hx i 1) (by positivity)).trans (hE j hj i hi)

#print axioms capIE
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
