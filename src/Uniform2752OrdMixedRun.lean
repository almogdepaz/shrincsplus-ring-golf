import Uniform2752OrdMixedReplay
import Uniform2754HighSourceOrderedEventOrdWindowRun
import Uniform2754HighSourceOrderedEventOrdCellCoordinate

/-!
# The mixed marker input through the full window run (item 4)

This module completes `Uniform2752OrdMixedReplay`. It has mixed twins of the remaining consumers
of `Replay.Markers`:

* `Replay.backward_mixed` and `Replay.price_mixed` are the twins of WindowRun's `backward` and
  `price`;
* `Coordinate.MixedRealization` and `Coordinate.bound_mixed` are the twins of CellCoordinate's
  `Realization` and `bound`.

**Which `MarkerStep` consumers switch.** On main, `MarkerStep` is consumed only through
`Replay.Markers`, along the chain `checked_marker` → `Replay.middle` → `Replay.backward` →
`Replay.price` → `Late.Ordered.Coordinate.bound` (through its `Realization.markers` field). Each
link now has a mixed twin with `MixedMarkers` in place of `Markers`:

* `middle_mixed` (in OrdMixedReplay);
* `backward_mixed`;
* `price_mixed`;
* `bound_mixed`.

None of the twins needs `Pads` (`WindowRow.Padding`), because the padding is proved pointwise
(`keyPrice_le_pad`) instead of being assumed. The constant-mass row check `Checked.rows` is
replaced by the row check inside `MixedStep`. Only `Checked`'s fees, nn and mono fields are used.
The original statements are unchanged.

**`fixed_block`.** This removes no hypothesis of `fixed_block` (OrdBellmanBlock). Its
start-of-block premise `hc : ∀ y, K y → decide (onS k x y a) = c` belongs to the Bellman route
(`BellmanCompare.compare_*`), and neither `Replay` nor the mixed modules use that route. On the
Replay route, the start-of-block information is the slot history's count
(`Slots.count : clipped … = c`). It is still required, now inside each term of `MixedStep`.

Named hypotheses are those of `MixedMarkers`, `Suffix`, the guard and `Checks`, as in the
originals. Joint satisfiability: the empty `MixedStep` family with `value = 0`, at any boundary
values `V ≥ 0`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Replay
variable (T : Replay) (k : Fin 3) (q m : ℕ)

theorem backward_mixed (h : T.Checks k q m)
    (G : ℕ → Population q → ℚ) (hm : T.MixedMarkers k q m G)
    (hs : T.Suffix k q G) (hg : exitChecks k q T.V 11 (G 11))
    (d : ℕ) (hl : T.first ≤ d) (hr : d ≤ 11) :
    exitChecks k q T.V d (G d) := by
  induction hr using Nat.decreasingInduction with
  | self => exact hg
  | of_succ d hd ih =>
    let b : Fin 11 := ⟨d,hd⟩
    have he : exitChecks k q T.V (b.val+1) (G (b.val+1)) := ih (by omega)
    by_cases ht : b.val < T.stop
    · exact T.middle_mixed k q m h G hm b hl ht he
    have hs' : T.stop ≤ b.val := le_of_not_gt ht
    have eq : G d = fun w => charge k b w (T.rule b) * G (d+1) w := funext (hs b hs')
    rw [eq]
    exact exit_plain k b _ _ _ (h.suffixRows b hs' hd) he

theorem price_mixed (h : T.Checks k q m)
    (G : ℕ → Population q → ℚ) (hm : T.MixedMarkers k q m G)
    (hs : T.Suffix k q G) (hg : exitChecks k q T.V 11 (G 11)) :
    avg (fun z => accumulated k T.rule 0 T.first z * G T.first z) ≤ T.amount k q := by
  have hd := h.order.trans h.end_le
  have he := T.backward_mixed k q m h G hm hs hg T.first le_rfl hd
  rw [amount,price_tail]
  exact from_zero_conditional k q T.rule T.V T.first hd h.prefixRows (G T.first) he

#print axioms backward_mixed
#print axioms price_mixed
end Replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open scoped Classical
noncomputable section
variable {k : Fin 3} {n j : ℕ} {m : Fin 9}
open Reentry.Uniform2754.HighSource.EventObl.VisitBound
  (Replay Population accumulated exitChecks)

namespace Coordinate
variable (C : Coordinate n) (k : Fin 3) (m : Fin 9)

/-- `Realization` with the mixed marker input. -/
structure MixedRealization : Prop where
  markers : C.T.MixedMarkers k n (m.val+3) C.G
  suffix : C.T.Suffix k n C.G
  guard : exitChecks k n C.T.V 11 (C.G 11)

theorem bound_mixed (hp : C.MixedRealization k m) (hn : C.Numeric k m) :
    C.cost k ≤ C.T.amount k n :=
  C.T.price_mixed k n (m.val+3) hn.rows C.G hp.markers hp.suffix hp.guard

#print axioms bound_mixed
end Coordinate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
