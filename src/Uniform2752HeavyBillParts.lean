import Uniform2752LargeCut
import Alias29ContactsPairBudget

/-!
# `hH1` from its two parts

Statement first. `hH1_of_parts` proves the hypothesis `hH1` of
`Strong2754P.security_images2752_rankStep` (`Uniform2752FinalPProductRootCostV5`),

    10^6 * largeBill coreHeavy ≤ 71358/100,

from the named inputs of the two existing bounds on its parts:

* `hc`: `Paired.Checked k q true` at every tier endpoint `28 < q < edgeCut k`,
  `Paired.tierAt k q = q`. This is the hypothesis of `Paired.largeCharge`
  (`Alias29ContactsPairBudget`), which gives `largeBill (during bothRate) ≤ 62/10^6`.
* `hs`, `he`, `hm`, `hf`: the four row bounds of `large_note` (`Uniform2752LargeCut`, note
  `docs/reduction/Uniform2754WorkerThreeLarge.md` §1), stated verbatim, which give
  `10^6 · largeBill (during deepRate) ≤ 520,025,277 / 2^20`.

`coreSplit` (`Alias29Balance`) splits `largeBill coreHeavy` into those two parts, so
`10^6 · largeBill coreHeavy ≤ 62 + 520,025,277/2^20 = 557.935 ≤ 713.58`, a margin of 155.65 μG.

Hypotheses, satisfiable together: they are the hypotheses of `Paired.largeCharge` and of
`large_note`, which are independent (one concerns the shallow / direct-hit quote tables, the
other the deep-row sums; they share no variable but the event family `A`, which only `he` and
`hm` use). Each is the true value of its left side under the notes' claims. No hypothesis is
added beyond those two theorems'.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

namespace HeavyBillParts

/-- `hH1` of `security_images2752_rankStep`, from the endpoint quote checks of
`Paired.largeCharge` and the four row bounds of `large_note`. -/
theorem hH1_of_parts (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (hc : ∀ k q, 28 < q → q < edgeCut k → Paired.tierAt k q = q → Paired.Checked k q true)
    (hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316)
    (he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
        ≤ 390492639)
    (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
      else 0) ≤ 9286386)
    (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
      else 0) ≤ 114961936) :
    10^6 * largeBill coreHeavy ≤ 71358/100 := by
  have hb := Paired.largeCharge hc
  have hd := large_note A hs he hm hf
  rw [coreSplit, mul_add]
  have hb' : 10^6 * largeBill (during bothRate) ≤ 62 := by
    have := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ) ≤ 10^6)
    norm_num at this ⊢
    linarith
  have hsum : (62 : ℚ) + 520025277 / 2^20 ≤ 71358/100 := by norm_num
  linarith

#print axioms hH1_of_parts

end HeavyBillParts
end
end Short2755.Primary.RootGame.Alias29.Reentry
