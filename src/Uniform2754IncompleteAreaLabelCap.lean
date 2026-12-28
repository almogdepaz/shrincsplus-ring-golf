import Uniform2754IncompleteMarkerSplit
import Uniform2754IncompleteTerminalRound
/-!
An `r`-free cap on the label price.

`labelPrice R r j` is an upper `r`-th root of `(2^j-1)^(r-1)`.  At the terminal root grid it is at
most `2^j-1` for every `r ≠ 1`: the grid point `2^j-1` is itself a root bound, since
`(2^j-1)^(r-1) ≤ (2^j-1)^r`.  So the marked price `1 + x·labelPrice` of an area spot is at most
`1 + x·(2^j-1)` whatever the root, and one area side serves every required root.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open scoped Classical
noncomputable section
namespace Suffix
namespace AnyCut

theorem labelUp {r : ℕ} (hr : r ≠ 1) (j : ℕ) :
    Terminal.grid.up r (labelBase j ^ (r-1)) ≤ labelBase j := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 0 := by omega
    simp [Terminal.grid,_root_.Uniform2754.IncompleteRows.RootGrid.roots]
  simp only [Terminal.grid]
  generalize_proofs hs
  set s := Terminal.tier r (labelBase j ^ (r-1))
  have spos : (0:ℚ≥0) < s := by exact_mod_cast hs
  have one : 1 ≤ 2^j := Nat.one_le_two_pow
  have e : labelBase j = (((2^j-1)*s : ℕ) : ℚ≥0)/s := by
    apply NNRat.coe_injective
    simp only [labelBase,NNRat.coe_mk,NNRat.cast_div,NNRat.cast_natCast]
    rw [Nat.cast_mul,Nat.cast_sub one]
    push_cast
    field_simp
  have bound : labelBase j ^ (r-1) ≤ labelBase j ^ r := by
    rcases Nat.eq_zero_or_pos j with j0 | jpos
    · subst j0
      have z : labelBase 0 = 0 := by
        apply NNRat.coe_injective
        simp only [labelBase,NNRat.coe_mk,pow_zero,sub_self]
        rfl
      rw [z,zero_pow (by omega),zero_pow (by omega)]
    apply pow_le_pow_right₀ _ (Nat.sub_le r 1)
    have two : 2 ≤ 2^j := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^j := Nat.pow_le_pow_right (by decide) jpos
    rw [←NNRat.coe_le_coe]
    simp only [labelBase,NNRat.coe_mk,NNRat.coe_one]
    have : (2:ℚ) ≤ 2^j := by exact_mod_cast two
    linarith
  conv_rhs => rw [e]
  apply _root_.Uniform2754.IncompleteRows.RootGrid.upper _ hs (by omega)
  rw [←e]
  exact bound

/-- The label price at the terminal grid is at most `2^j - 1` for every root but `1`. -/
theorem labelCap {r : ℕ} (hr : r ≠ 1) (j : ℕ) : labelPrice Terminal.grid r j ≤ 2^j - 1 := by
  unfold labelPrice
  have k := labelUp hr j
  have k' : ((Terminal.grid.up r (labelBase j ^ (r-1)) : ℚ≥0) : ℚ) ≤ ((labelBase j : ℚ≥0) : ℚ) :=
    NNRat.coe_le_coe.mpr k
  exact k'

#print axioms labelCap
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
