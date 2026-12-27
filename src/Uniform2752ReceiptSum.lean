import Uniform2752M1

/-!
# The combined receipt at K = 5713 (item 9 assembly, arithmetic only)

Transcribes §§1–3 of `docs/reduction/Uniform2754WorkerThreeReceiptSum.md` on the definitions of
`Uniform2752M1`, with `s = 5713/4002`, `f = 5713/4379` and `T = 2^20`.

Every input is a named hypothesis taken from a paper note or a generator, unrefereed:
* `hF` (F ≤ 1069.202906), `hY` (Y + C + G ≤ 2132570680/T), `hE` (E ≤ 1144): the allowance row of
  §1, which also covers the natural and paid rows;
* `hD` (D ≤ 520025277/T): Large;
* `hV` (V ≤ 109) and `hH` (H ≤ 168): the paired high and the heavy allowance of §2;
* `hfee` (9578.744634129), `hSM` (27936.335913419) and `hSE` (9190.958993358): the grid ceilings
  of §3, from the pinned and ordinary generators.

`receipt_sum` proves the note's conclusions:
* `ℓ = receiptTotal ≤ 4256.302791438` and `M1 ℓ ≤ 9711.805207765`;
* `high = f·V + s·(D + H + 2/10^10) ≤ 1090`;
* `mean = SM + M1 ℓ ≤ 40000`;
* `regular = fee + M1 ℓ + R ≤ 19573` with the forecast reserve `R = 10^6·30980811/151·10^12`;
* `regular + high ≤ 20663 ≤ 21150` and `high ≤ 1150`.

`receipt_window` gives the two `m1_window` hypotheses on top of these when `z ≤ 348` and
`B + P ≤ 3200`. `receipt_natural` is the natural row: `ℓ ≤ 4192.668199486` and
`M1 ℓ ≤ 9620.964522153`.

None of this proves a price. Hypotheses, satisfiable together: every input set equal to its
bound, e.g. `F = 1069202906/10^6` and `Y = 2132570680/T`, `C = G = 0`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

/-- The scaled high price of §2. -/
def highPrice (V D H : ℚ) : ℚ := 5713/4379 * V + 5713/4002 * (D + H + 2/10^10)

/-- The forecast reserve `R`. -/
def reserveR : ℚ := 10^6 * (30980811 / 151000000000000)

theorem receipt_sum {F Y C G E D V H fee SM : ℚ}
    (hF : F ≤ 1069202906/10^6) (hY : Y + C + G ≤ 2132570680/2^20) (hE : E ≤ 1144)
    (hD : D ≤ 520025277/2^20) (hV : V ≤ 109) (hH : H ≤ 168)
    (hfee : fee ≤ 9578744634129/10^9) (hSM : SM ≤ 27936335913419/10^9) :
    receiptTotal F Y C G E ≤ 4256302791438/10^9 ∧
      M1 (receiptTotal F Y C G E) ≤ 9711805207765/10^9 ∧
      highPrice V D H ≤ 1090 ∧
      SM + M1 (receiptTotal F Y C G E) ≤ 40000 ∧
      fee + M1 (receiptTotal F Y C G E) + reserveR ≤ 19573 ∧
      fee + M1 (receiptTotal F Y C G E) + reserveR + highPrice V D H ≤ 20663 ∧
      highPrice V D H ≤ 1150 := by
  have hl : receiptTotal F Y C G E ≤ 4256302791438/10^9 := by
    unfold receiptTotal; norm_num at hY ⊢; linarith
  have hm : M1 (receiptTotal F Y C G E) ≤ 9711805207765/10^9 := by
    unfold M1 receiptTotal; norm_num at hY ⊢; linarith
  have hh : highPrice V D H ≤ 1090 := by
    unfold highPrice; norm_num at hD ⊢; linarith
  have hr : reserveR ≤ 21/100 := by unfold reserveR; norm_num
  refine ⟨hl, hm, hh, ?_, ?_, ?_, hh.trans (by norm_num)⟩
  · norm_num at hSM hm ⊢; linarith
  · norm_num at hfee hm ⊢; linarith
  · norm_num at hfee hm ⊢; linarith

/-- The `m1_window` hypotheses at `z ≤ 348`, `B + P ≤ 3200`. -/
theorem receipt_window {F Y C G E SE SM z B P : ℚ}
    (hF : F ≤ 1069202906/10^6) (hY : Y + C + G ≤ 2132570680/2^20) (hE : E ≤ 1144)
    (hSE : SE ≤ 9190958993358/10^9) (hSM : SM ≤ 27936335913419/10^9)
    (hz : z ≤ 348) (hbp : B + P ≤ 3200) :
    meanTotal SM (receiptTotal F Y C G E) / (5713/4002) ≤ 40000 ∧
      excessTotal SE (receiptTotal F Y C G E) + z + B + P ≤ 22451 := by
  have hl : receiptTotal F Y C G E ≤ 4256302791438/10^9 := by
    unfold receiptTotal; norm_num at hY ⊢; linarith
  have hm : M1 (receiptTotal F Y C G E) ≤ 9711805207765/10^9 := by
    unfold M1 receiptTotal; norm_num at hY ⊢; linarith
  constructor
  · unfold meanTotal
    rw [div_le_iff₀ (by norm_num)]
    norm_num at hSM hm ⊢; linarith
  · unfold excessTotal
    norm_num at hSE hm ⊢; linarith

/-- The natural row of §1. -/
theorem receipt_natural {F Y C G E : ℚ}
    (hF : F ≤ 1062628088447/10^9) (hY : Y + C + G ≤ 2132570680/2^20)
    (hE : E ≤ 1139739434/2^20) :
    receiptTotal F Y C G E ≤ 4192668199486/10^9 ∧
      M1 (receiptTotal F Y C G E) ≤ 9620964522153/10^9 := by
  have hl : receiptTotal F Y C G E ≤ 4192668199486/10^9 := by
    unfold receiptTotal; norm_num at hY hE ⊢; linarith
  refine ⟨hl, ?_⟩
  unfold M1 receiptTotal; norm_num at hY hE ⊢; linarith

#print axioms receipt_sum
#print axioms receipt_window
#print axioms receipt_natural

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
