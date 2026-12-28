import Uniform2754ChainWarmProofRows

/-!
The direct input to Bulk.retain_natural on the 2,752 physical route.
The assumptions are the individual load witnesses, q = 3 through 28.
See docs/reduction/WarmDirect2752.md.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

namespace Direct2752

/-- Billionths of a µG per load, starting with load one. -/
def ceilings : List ℕ :=
  [0, 0, 147525, 37353309, 362714329, 670876215, 3953141624, 380841687, 929459554,
   2562917908, 7066327100, 10413237000, 18407284010, 29841000956, 42361665578,
   53999787463, 63198964327, 73112600187, 78254531544, 82957252879, 83738306650,
   81462563709, 70458554008, 63875645420, 59540516735, 45655737203, 49728563421,
   35944194442]

def price (i : Fin 28) : ℚ := (ceilings.getD i.val 0 : ℚ) / 10^9

theorem price_sum : (∑ i, price i) = 958914184783 / 10^9 := by decide +kernel

/-- Combine different local policies without using a terminal-deck hypothesis. -/
theorem direct_of_loads
    (paid : ∀ i : Fin 28, 3 ≤ i.val + 1 → Tight.Witness (2^500) i (price i)) :
    directPrice (2^500)
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤
      958914184783 / 10^9 := by
  obtain ⟨keep, hk⟩ := glue (y := price) paid
  have hu : 0 < (2 : ℕ)^500 := by positivity
  refine (planLimit hu (covers hu keep)).trans ?_
  rw [total, ← price_sum]
  apply sum_le_sum
  intro i _
  by_cases h : i.val + 1 ≤ 2
  · simp only [charge, planRate, if_pos h, mul_zero, sum_const_zero, zero_mul]
    unfold price
    positivity
  exact hk i (by omega)

end Direct2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
