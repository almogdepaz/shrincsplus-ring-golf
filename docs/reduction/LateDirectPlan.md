# O3 · Proof plan for the shared late calculation

Use the [shared suffix](LateDirectShared.md) with no stored pages. Fix
n = i.val + 1, 7 ≤ n ≤ 28 and u = Event.width k. The following statements
are in dependency order. A plan entry does not imply that a proof exists.

1. **LateDirectFresh.** For `Width u`, `Width v`, u ≤ v and 2 ≤ b,
   `startRate v b ≤ startRate u b`. Also `starts v b = starts u b`.
2. **LateDirectBranch.** For a common nonnegative gain H and 2 ≤ b,
   `branch u b n h L H / scale u b n 1 ≤ branch 16 b n h R H / scale 16 b n 1`
   in ℚ, when the normalized lists are ordered by `Below` and have length
   at most n. Apply to `Sat.rates` and `Packed.pool` with the same arguments.
   Use `leftCut` and `rightCut` before comparison, so a difference of
   upper bounds never stands in for the pooled suffix.
3. **LateDirectStep.** For valid states and common deck A, invoice I and
   successor Q, `Sat.advance u b n A I Q ≤ Sat.advance 16 b n A I Q`
   pointwise for b ≥ 2. Derive the integer inequality by clearing the
   two positive denominators. Separately show that the width-16 deck
   satisfies `Agrees A 28 u b` there, using the common starting slot.
4. **LateDirectInputs.** For blocks 8–10 the four-date invoice of
   [the replay](Uniform2754WorkerThreeLate.md#2-a-choice-of-invoices)
   satisfies `Sat.Invoices n (satSheet u n) I` for each width. Show the
   computed rates agree with the deck and the computed invoices bound I.
   These require proofs about the input calculations themselves.
5. **LateDirectPage.** Compute the next column from the packed dot products
   of the previous one, adding one unit after upward rounding. A successful
   row lookup returns a value at least `Sat.advance` on that state if each
   positive successor has a valid upper value. Missing such a key fails.
   Prove this by splitting at the cut, recovering the column sums with
   checked carry bounds and applying `Sat.roundLE`.
6. **LateDirectRun.** Compute blocks 10 down through 2 once, then 1 and 0
   separately for each width. If `check n u N = true`, backward induction
   using steps 3–5 gives `Sat.result u n A I ≤ N`. At the last step use
   the binomial weights of `Sat.result`. Evaluate checks for the 66 original
   numerators using kernel reduction in bounded batches.
7. **LateDirectHigh.** Apply `Census.satDirect` with this A, I and
   `N = directNumerator k i`. Unfold `satUnit`, `acrossDates` and
   `directFee` to get exactly `∀ k i, 7 ≤ i.val+1 → acrossDates direct k i
   ≤ directFee k i (directNumerator k i)`, the high premise of
   [weightedDirect](../../src/Uniform2754ChainLateProofDpDirectBound.lean).

## Reuse within a page

In a fixed load and block the continuation vector depends on a = h+d
and the four outputs of `carry`. A column product additionally depends
on the incoming bit, h and e (l = d−e). Cache on these arguments before
multiplying by the state-specific triangle weights. This is an equality,
so the 8,201 ppm margin is preserved. The count includes zero weights.
