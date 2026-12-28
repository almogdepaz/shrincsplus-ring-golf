# When a single outer offer can appear in a pass

**Exclude outer-only service.** An outer offer with no visit, successful send or inner witness cannot pass in the original signer test. Its mass as a pass is exactly zero under any distribution on keys. A helper offering only the outer child can still be part of a genuine pass. The companion inner child can come from a different helper. The distinction matters for the [projected observation](ThreeGridPooled.md). The existing Lean test already distinguishes the two cases.

## Exact test

Fix an original date d<j, let y be the sibling site and let b be the target turn. In [beforeEq](../../src/Uniform2754ChainThreeWords.lean) success is equivalent to Direct or Immediate. [Immediate](../../src/Alias29ContactsRepair.lean) requires a witness for **each** child. By [Pair](../../src/Alias29ContactsGuard.lean), a witness at site x for child c means 2x or 2x+1 equals 2y+c modulo 2049. Thus, writing V for a visit, S for a send meeting the rank threshold, I for coverage of child b and O for coverage of child 1−b, the test is

    V ∨ S ∨ (I ∧ O).

All quantifiers here are over the original helpers. The inserted carrier cannot supply a missing witness. If one helper covers both, its consecutive pair equals the sibling's consecutive pair in the same order (reversal would imply 2=0). Invertibility of doubling gives x=y, a visit. So without a visit the two witnesses must be distinct. Projecting both flags to O admits the additional case ¬V ∧ ¬S ∧ O ∧ ¬I.

## Two prefixes checked against the same test

Run `python3 -I -B docs/reduction/scripts/three_grid_inner.py`. Take j=11, width 16, row 10, shape 2. The target owner and first twelve turns are zero. Pack the helper owner and twelve turns as one integer. Use 4, 514, 513, 513, 6150, P and eight copies of 4096. For the three named markers take next turns 0, 1, 0, giving 1028, 1027, 1026, with the required outward turn for near thereafter. Use target ranks for all helpers except P in the third word. There take target (0,0,4,8) and P (0,4,8,0), both in the middle alphabet.

Helper 4 sends through slot 8 and visits at 9. At slot 10 the sibling is 1, with children 2 and 3. Nobody visits or sends. Helper 6150 has site 1026 and children 3 and 4.

* P=4096 supplies no inner child. The first original miss is 10. The projected schedule incorrectly passes 10 and first misses at 11. No completion of this prefix can have its first original miss at 11.
* P=6149 has site 1025 and children 1 and 2. The pair now passes at 10. At 11 this helper sends but loses the rank comparison 0 against 8. Both schedules first miss at 11.

The positive example checks the local draw and schedule rules. Existence of a signing key realizing a prescribed entire draw is unnecessary for the exclusion.

## A witness filter without observing every inner contact

Keep the projected visit, send and outer flags. Add a row parameter W assigning each d<j either none or an original label. It can be chosen canonically for every successful physical row and rank draw.

1. At none require a direct pass. Use a [pass demand](../../src/Uniform2754ChainThreeSlots.lean) with served equal to V and the original sends.
2. At some i require O, and a **miss** on that same direct slot. This enforces ¬V and all ranked sends failing. In the local support of i require the original inner flag at d. In every original label preceding i require absence of that inner flag. No later label needs to reveal it. The only additional per-seed test is at the dates for which W selects that label or a later one. Never consult the duplicated projected flag for this test.
3. At j retain the existing relaxed direct miss or require the original miss separately. At later dates leave restart demands unchanged. The claim of equivalence here concerns passes strictly before j.

For a physical pass choose none whenever direct succeeds. Otherwise Immediate supplies an inner witness and an outer witness. Choose the least inner witness. Conversely a nonempty filtered product with a successful rank test supplies exactly the witnesses required above. At a fixed draw the two alternatives are disjoint and the chosen witness is unique. This proves the pass equivalence for every supported tuple of seeds and ranks.

Index the [grid](../../src/Uniform2754ChainThreeGrid.lean) by W outside the label product, retaining one copy per W and projected row. At some i an outer offer is a deterministic test on projected flags, so rows failing it can be discarded. Intersect labelSeeds with the stated inner predicates **before** testing nonemptiness, taking peaks and evaluating feeAt. Apply the same predicates on the covering guides. They depend only on the head and the individual seed, and are stable under the same terminal swaps as recordView. The rank requirements still factor by word because the slot type is fixed by W. The policy and supply must remain common across W. This gives a cover without selecting a cheapest witness after pricing. Charging separate witness supports may increase summed peaks, so the filtered book needs a fresh upper calculation.

The directed row-10 residual of about 0.129 μG for the relaxed projection is a **lower** bound. Omitting all isolated outer passes from a retained family can also omit valid pairs like the second example. Neither number is a sufficient rebooking amount. The appropriate change is to restore the missing witness requirement in the proposed projection and price that cover.
