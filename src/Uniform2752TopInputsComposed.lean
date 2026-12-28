import Uniform2752TopInputs
import Uniform2752Receipt
import Uniform2754ChainLateProof

/-!
Statement and proofs; built by the lead before landing.

Four compositions under `SecurityInputsNarrow.top2752` (docs/reduction/TopInputs2752.md, section 3),
and `top2752'`, which is `top2752` with all four put in. Each composition replaces some
hypotheses of `top2752` with smaller or more concrete inputs:

* **hH1, trivial cover.** It replaces `Rp`, `hR`, `A`, `B₁`-`B₄`, `h₁`-`h₄` and `cover` by
  `Rp := prob q (Event.regular k)`, `hR := le_rfl`, `A := True`, `Bᵢ := ∅`, with `hᵢ` by `card ∅ = 0`
  and `cover` vacuous (the witness the `HeavyBillParts` docstring describes). `h16`, `h32` and `h64`
  then speak of the true `prob q (Event.regular k)`, and `rest` and `hm` lose their `∧ A` conjunct.
* **late, from the rows.** It replaces `late : lateSum ≤ L` and `hL` by
  `row : ∀ j : Fin 44, 32 ≤ j → ∀ k i, 3 ≤ i+1 → Late.cell j k i ≤ Late.ticks j k i`, at
  `L := 864437447/2^20` (`Late.bill`; `late_of_rows`). `hL` holds by `norm_num`.
* **joint, by class.** It replaces `joint : totalCost exactRows ≤ J` by
  `triple : totalCost tripleRows ≤ Y`, `other : totalCost otherRows ≤ C` and
  `gap : totalCost gapRows ≤ G` at `J := Y + C + G` (`splitTotal`; `joint_of_classes`), so `hJ`
  becomes `Y + C + G ≤ 2034`.
* **retain, from the table.** It replaces `retain : ∑ retainedAt ≤ F + 0.123` by
  `table : 10^6 · tableCost (posted (netComputed guide) 26) ≤ F` for a `guide : Guide`
  (`numerical26`, `retained_exact`; `retain_of_table`, the first step of `Receipt.small`).
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum
open scoped Classical
noncomputable section

/-- `retain` from the table field of the receipt (as in `Receipt.small`). -/
theorem retain_of_table (guide : Guide) {F : ℚ}
    (table : 10^6 * tableCost (posted (netComputed guide) 26) ≤ F) :
    (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000 := by
  have four := numerical26 guide (x := F) (by
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)]
    linarith only [table])
  rw [retained_exact, div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 10^6)] at four
  exact four

/-- `joint` from the three class bounds, by `splitTotal`. -/
theorem joint_of_classes {Y C G : ℚ} (triple : totalCost tripleRows ≤ Y)
    (other : totalCost otherRows ≤ C) (gap : totalCost gapRows ≤ G) :
    totalCost exactRows ≤ Y + C + G := by
  rw [splitTotal]
  linarith only [triple, other, gap]

/-- `late` from the per-cell rows, by `Late.bill`. -/
theorem late_of_rows (row : ∀ j : Fin 44, 32 ≤ j.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      Late.cell j k i ≤ Late.ticks j k i) :
    lateSum ≤ 864437447 / 2^20 :=
  Late.bill row

#print axioms retain_of_table
#print axioms joint_of_classes
#print axioms late_of_rows

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

namespace SecurityInputsNarrow

variable [Fact (_root_.Uniform2754.ChainDetailed.Product.RankStepHoldsNarrow
  _root_.Uniform2754.ChainDetailed.Product.SharedEBank.sharedEBank)]

/-- **`top2752` with the four compositions put in.** The inputs left are the certificate
evidence `k m a`, the reader `R`, the keygen floor `hkg`, the three sweeps at the true regular
probabilities, the deep rows `rest`, `hm` and `hf` without the cover event, the receipt table with
its guide, the three interior classes, the late rows, and the caps `hF` and `hJ`. -/
theorem top2752' {K Salt Body : Type}
    (k : _root_.Alias29.U2752.KeyEvidence _root_.Alias29.U2752.images2752 K)
    (m : _root_.Alias29.U2752.SignEvidence _root_.Alias29.U2752.images2752 Salt Body)
    (a : _root_.Alias29.U2752.AverageEvidence _root_.Alias29.U2752.images2752)
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → External.Strong2754P.Reader2752 a Q)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .keygen sk))
    (h16 : sweepSum (fun k q => prob q (fun a r => Event.regular k a r)) 0 ≤ 1199707)
    (h32 : sweepSum (fun k q => prob q (fun a r => Event.regular k a r)) 1 ≤ 4037459)
    (h64 : sweepSum (fun k q => prob q (fun a r => Event.regular k a r)) 2 ≤ 47150)
    (rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r) else 0)
        ≤ 390189042)
    (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r)
      else 0) ≤ 9286386)
    (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
      else 0) ≤ 114961936)
    (guide : Ordinary2754.Guide) {F Y C G : ℚ}
    (table : 10^6 * tableCost
      (Ordinary2754.Triple.Seam.PhysicalSum.posted
        (Ordinary2754.Triple.Seam.PhysicalSum.netComputed guide) 26) ≤ F)
    (triple : Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.tripleRows ≤ Y)
    (other : Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.otherRows ≤ C)
    (gap : Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.gapRows ≤ G)
    (row : ∀ j : Fin 44, 32 ≤ j.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      Ordinary2754.Triple.Repair.Lag.Physical.Late.cell j k i ≤ Ordinary2754.Triple.Repair.Lag.Physical.Late.ticks j k i)
    (hF : F ≤ 15335/10) (hJ : Y + C + G ≤ 2034) :
    _root_.ShrincsGolf.Certificate _root_.Alias29.U2752.images2752 502029 :=
  top2752 k m a R hkg (fun k q => prob q (fun a r => Event.regular k a r))
    (fun _ _ _ _ => le_rfl) h16 h32 h64 (fun _ _ _ _ => True)
    (fun _ _ _ _ => ∅) (fun _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅)
    (fun _ _ _ _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    (fun _ _ _ _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    (fun _ _ _ _ _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    (fun _ _ _ _ _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    (fun _ _ _ _ h => (h trivial).elim)
    (by simpa only [and_true] using rest) (by simpa only [and_true] using hm) hf
    (Ordinary2754.Triple.Repair.Lag.Physical.retain_of_table guide table)
    (Ordinary2754.Triple.Repair.Lag.Physical.joint_of_classes triple other gap)
    (Ordinary2754.Triple.Repair.Lag.Physical.late_of_rows row) hF hJ (by norm_num)

#print axioms top2752'

end SecurityInputsNarrow
end
end Short2755.Primary.RootGame.Alias29.Reentry
