import Uniform2752FinalPProductCell6_16Data
import Uniform2752FinalPGuardSupported

/-!
# Cell (6, 16): the parallel guard definitions are the generic ones at q = 6

Cell (6, 16) builds its guard table on parallel definitions in `Cell6_16Defs` (`guardIdx6`,
`computeGuardFee6`, `guardFeeLeaf6`, `buildGuardFeeBank6`, `arrivals6`, `guardNum6With`,
`guardDen6`). This module ties them to the generic `CellCommon` definitions at `q = 6`.

* `guardIdx6`, `arrivals6`, `guardDen6` and `guardNum6With` equal `guardIdx`, `arrivals`,
  `guardDen 6` and `guardNumWith 6` by `rfl`. Their bodies are the same up to a bound-variable
  name, with `6` in place of `q`.
* `guardFeeLeaf6` is **not** `guardFeeLeaf 6` by `rfl`, but the two agree on every index.
  `computeGuardFee6` uses `guardBaseNum6 = guardBase1Num / 2` and `guardBaseDen6 = 3 · guardBase1Den`,
  where `computeGuardFee 6` uses `guardBase1Num` and `6 · guardBase1Den`. Each branch is a ceiling
  of a ratio whose numerator and denominator are both homogeneous of degree 2 in `(thN, thD)`,
  so the common factor 4 cancels. `leaf_eq` checks equality on all 1715 live leaves by kernel
  computation, and both functions are 0 from 1715 on (`7 · 245 = (min 6 8 + 1) · 245`).
* `gBank6_16` is a value of the cell's own copy of the `NatBank` type (`Cell6_16.NatBank`, a
  separate inductive with the same constructors), so it is not even of the generic type.
  `natBuild_get6` re-proves `natBuild_get` for it.
* `buildGuardFeeBank6` has depth 11, while `buildGuardFeeBank 6` has depth 12, so the banks are
  different trees and **not equal** as `NatBank`s. `bank_get` shows they agree on every index
  below 2048, which covers every index the guard reads (`guardIdx k t r ≤ 1714` for `k ≤ 6`,
  `t ≤ 4`, `r ≤ 48`). At indices of 2048 and above the depth-11 bank wraps around, so the two
  `get`s differ there in general.
* `guardNum6_eq` and `G6_16_eq`: for `s.k ≤ 6` and `r ≤ 48`,
  `G6_16 s r = guardOf 6 (buildGuardFeeBank 6) s r`. So on every `Supported 6 j s` and
  `r ≤ 48`, `G6_16` is the generic guard table (`G6_16_supported`).
* `guardRun6_16`: hence the generic guard bound `guardRun_supported` holds for `G6_16`.

So cell (6, 16) can use the generic guard-bank bounds pointwise on its support. It cannot use a
statement that needs `gBank6_16 = buildGuardFeeBank 6` or `G6_16 = guardOf 6 _` as functions,
since both are false off the read indices. No hypotheses beyond the stated ranges, which are met
for instance at `s = ⟨0,0,0,0,0⟩`, `r = 0`.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell6_16
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon (guardIdx guardFeeLeaf buildGuardFeeBank
  arrivals guardNumWith guardDen guardOf natBuild_get)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem guardIdx_eq (k t r : ℕ) : guardIdx6 k t r = guardIdx k t r := rfl
theorem arrivals_eq (h w f : ℕ) : arrivals6 h w f = arrivals h w f := rfl
theorem guardDen_eq (s : Mix.State) : guardDen6 s = guardDen 6 s := rfl

theorem leaf_eq : ∀ i < 1715, guardFeeLeaf6 i = guardFeeLeaf 6 i := by decide +kernel

/-- `natBuild_get` for the cell's own `NatBank` copy. -/
theorem natBuild_get6 (f : ℕ → ℕ) :
    ∀ (d base stride idx : ℕ), idx < 2 ^ d →
      (Cell6_16.NatBank.build f d base stride).get idx = f (base + idx * stride)
  | 0, base, stride, idx, h => by
      have h0 : idx = 0 := by omega
      subst h0
      simp [Cell6_16.NatBank.build, Cell6_16.NatBank.get]
  | d + 1, base, stride, idx, h => by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hdiv : idx / 2 < 2 ^ d := by omega
      simp only [Cell6_16.NatBank.build, Cell6_16.NatBank.get]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, natBuild_get6 f d base (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) = idx := by omega
        congr 1
        calc base + (idx / 2) * (2 * stride) = base + (2 * (idx / 2)) * stride := by ring
          _ = base + idx * stride := by rw [hid]
      · rw [if_neg he, natBuild_get6 f d (base + stride) (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) + 1 = idx := by omega
        congr 1
        calc (base + stride) + (idx / 2) * (2 * stride) = base + (2 * (idx / 2) + 1) * stride := by
              ring
          _ = base + idx * stride := by rw [hid]

theorem bank_get (i : ℕ) (hi : i < 2048) :
    gBank6_16.get i = (buildGuardFeeBank 6).get i := by
  rw [gBank6_16_eq]
  unfold buildGuardFeeBank6 buildGuardFeeBank
  rw [natBuild_get6 _ 11 0 1 i (by norm_num; omega), natBuild_get _ 12 0 1 i (by norm_num; omega)]
  simp only [zero_add, mul_one]
  by_cases h : i < 1715
  · exact leaf_eq i h
  · unfold guardFeeLeaf6 CellCommon.guardFeeLeaf
    rw [if_pos (by omega), if_pos (by simp; omega)]

theorem guardNum6_eq (s : Mix.State) (r : ℕ) (hk : s.k ≤ 6) (hr : r ≤ 48) :
    guardNum6 s r = guardNumWith 6 (buildGuardFeeBank 6) s r := by
  unfold guardNum6 guardNum6With guardNumWith
  dsimp only
  rw [arrivals_eq]
  congr 2
  apply List.map_congr_left
  intro t ht
  have ht5 : t < 5 := List.mem_range.mp ht
  rw [guardIdx_eq]
  exact bank_get _ (by unfold CellCommon.guardIdx; omega)

theorem G6_16_eq (s : Mix.State) (r : ℕ) (hk : s.k ≤ 6) (hr : r ≤ 48) :
    G6_16 s r = guardOf 6 (buildGuardFeeBank 6) s r := by
  unfold G6_16 guardOf
  rw [guardNum6_eq s r hk hr, guardDen_eq]

theorem G6_16_supported {j : ℕ} {s : Mix.State} (hs : Supported 6 j s) (r : ℕ) (hr : r ≤ 48) :
    G6_16 s r = guardOf 6 (buildGuardFeeBank 6) s r :=
  G6_16_eq s r (hs.k_le.trans (min_le_left _ _)) hr

theorem guardRun6_16 (j : ℕ) (s : Mix.State) (hs : Supported 6 j s) (r : ℕ) (hr : r ≤ 48) :
    2^40 * Saturate.run
        (fun t => PhysicalRanks.cellGuardFee s.k t (laneTheta 6 s.k r))
        (PhysicalRanks.probs
          (PhysicalRanks.rates s.h s.w (6 - s.k - s.x - s.y - s.h - s.w))) 0 ≤ G6_16 s r := by
  rw [G6_16_supported hs r hr]
  exact guardRun_supported 6 j s hs r hr

#print axioms guardIdx_eq
#print axioms arrivals_eq
#print axioms guardDen_eq
#print axioms natBuild_get6
#print axioms leaf_eq
#print axioms bank_get
#print axioms guardNum6_eq
#print axioms G6_16_eq
#print axioms G6_16_supported
#print axioms guardRun6_16
end Uniform2754.ChainDetailed.Product.Cell6_16
