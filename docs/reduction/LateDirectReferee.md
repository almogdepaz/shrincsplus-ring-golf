# Review of the shared late operator at 2,752 bytes

The width-16 comparison in [Shared](LateDirectShared.md) has the
correct direction and bounds the high-load **direct** term of the
Lean ledger. The 623 µG estimate is for this term alone. The late
line also includes the low direct loads, projection and incomplete
tickets. This review uses the definitions at 9ffaa8d4ff. It does
not certify an integrated build.

## Matching the row

Let h be the active count, d=e+l the total degree, D=den(u,b) and
M=16 radix(b). Fix a row at block b and an incoming bit. Write H(e,l)
for the natural gain before Packed.bump and let (α,β) range over
the row's list of integer pairs. The normalized branch is

    Σ_{e,l} [X^e Y^l] ∏ (1 + (α/D)X + (β/D)Y)
              · M^(n−h−d) H(e,l) / (4 M^(n+1)).

This follows from [scheduleNat](../../src/Uniform2754ChainPrefixProofUnify.lean)
with G = Packed.bump b n h H and scalar 4 M^(n+1).
The encoded amount contributes D^(n−d), and
[scale](../../src/Uniform2754ChainPrefixProofBranch.lean) divides
by D^n times the scalar. Thus normalization divides the degree-d
coefficient by D^d. The list length is at most n−h, so the bump
uses an ordinary nonnegative exponent. In the more general branch
comparison in [Plan](LateDirectPlan.md) one may keep the truncated
exponent inside G and assume only length ≤ n. Using branchEq
directly would instead require h + length ≤ n.

The normalized expression is a positive linear function of the gain.
In particular the same nonnegative test function G / (4 M^(n+1))
can be used in [Below](../../src/Uniform2754ChainPrefixProofBound.lean)
at both widths. Build Below by push, starting from empty lists.
By [NatGrid](../../src/Uniform2754ChainPrefixProofNatGrid.lean) the
band pairs use D/2048 exactly, including the exceptional first
pair of a cohort. Their fractions are unchanged. Each old pair
has both fractions num/D. For b=2,3,4 these are respectively
(1 + 1/(c(u−1)))/4096 with c=1,2,32. At b≥5 they equal 1/4096.
Hence width 16 majorizes both components. Sat.rates at age 1 omits
the y cohort, and the reachable age-1 windows have y=0. At age 2
use the tag 2 on z. At age 3 use the detailed list. The pooled
list with r=n−h has no old pairs at all.

Use [leftCut and rightCut](../../src/Uniform2754ChainPrefixProofTriangle.lean)
on [Sat.low and Sat.high](../../src/Uniform2754ChainLateProofSatRec.lean)
before comparing widths. For a fine row retain d < cut in low
and d ≥ cut in high, with different gain functions. At block zero
cut=n+1 and the latter sum is empty. At later blocks it selects
h+d>10. For a pooled row high uses cut zero and takes every degree.
It always reads Q.pool, even if the survivor count s is small.
Low uses Sat.next, so its switch to Q.pool tests s>10 separately.
These two tests cannot be interchanged. With equal-coordinate pool
pairs the univariate degree-d weight splits with multiplicities
choose(d,e), exactly the merge in LateRates.Rates.

For a common deck the gain uses applyPacked at bits 0 and bound 28.
[byPacket](../../src/Uniform2754ChainPrefixProofMatRow.lean) gives
the dot product on h+d ≤ n ≤ 28. Thus each Q coefficient is
nonnegative. The argument is also valid when the guarded packed
product falls back to direct summation. For b ≥ 2 the starting
slot is zero at every width in
[PairRankLite](../../src/Alias29ContactsPairRankLite.lean). This
is the only u dependence of calcTerm. Propagate equality through
gathered, Kernel.quoted, matrix, radixFor and slab. Consequently
the same sourceDeck 28 16 b satisfies Agrees for all three widths
there. Use the width-specific deck at 0 and 1.

## Invoices and induction

For b=8,9,10 the sheet in [SatBill](../../src/Uniform2754ChainLateProofSatBill.lean)
uses readySheet at n≤8 and selectedSheet otherwise. The latter tests
h+d < 4 through n=19 or h+d < 3 thereafter, before reading s.
Both use Ending.sliced and the same readyPool. In
[Ending.page](../../src/Uniform2754ChainPrefixProofLastPage.lean)
the remaining width dependence is the branch pair list and D,
now constant since D=4096 and num=1. Thus these are equal integer
sheets, without a change of normalization.

For every legal fine window put r=x+y+z. Take the sum of the four
other entries at r. On the eligible age-3 windows of
[Late §2](Uniform2754WorkerThreeLate.md#2-a-choice-of-invoices)
one may minimize this against the sum of the four kept entries.
Either the kept side wins at age 3 or r itself supplies the enclosing
witness. Use the four other entries at n−h in the pool. This proves
[Invoices](../../src/Uniform2754ChainLateProofSatInvoice.lean) for
the mathematical page including tags outside the replay, by taking
the other side there. Minimizing separately at each date would
not prove this disjunction. At the fourth date with the prefix output
forced true, tag 2 supplies the nonempty case and tag 0 plus twice
tag 1 supplies 4T+4(P−T)=4P. This is the multiplier in
[LastCoeff](../../src/Uniform2754ChainPrefixProofLastCoeff.lean).

Write L=2^(38n−151), and x=invoice+12+normalized continuation.
[roundLE](../../src/Uniform2754ChainLateProofSatRowCheck.lean)
identifies advance with L ceil(x/L), including the zero continuation
at block 10. Its excess over x is less than L. Replacing the width
by 16 at b≥2 increases x weakly for common Q. Increasing Q also
increases x weakly by the gain calculation. The shared evaluator
returns advance+L. This bounds the affine row x+L and therefore
also the exact row. Backward induction proves the claim through
block 2. Apply the same induction at widths u for 1 and 0 and sum
with choose(n,h)(u−1)^(n−h) at incoming false, age 3, origin h.
This is exactly Sat.result, including h>10 at the opening.

Finally [satDirect](../../src/Uniform2754ChainLateProofSatDirect.lean)
sums the dates 32–43 once. Its satUnit is the integer unit in
[directFee](../../src/Uniform2754ChainLateProofDpDirectScalar.lean).
The width power and Load.unitCap already occur there. No extra
factor of four, width or tick conversion is needed for the hi
premise of [weightedDirect](../../src/Uniform2754ChainLateProofDpDirectBound.lean).

## Gaps and how they affect the claim

1. **Scope of the bill.** The shared 652,781,403 ticks are only
   622.540859 µG rounded upward to six decimals. By
   [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
   add 16,334,585 low direct, 89,609,654 projected and 384,789,314
   incomplete ticks. This gives **1,143,514,956 ticks = 1,090.541 µG**
   rounded upward to thousandths. There are 56,055,988 ticks left
   under 1,199,570,944. Taking the original N in satDirect instead
   gives the weightedDirect allowance 723,609,753 for all direct
   loads. The full total is then **1,198,008,721 ticks = 1,142.511 µG**
   rounded upward, leaving 1,562,223 ticks. Both fit 1,144 µG.
   For the smaller total, use the computed openings themselves in
   satDirect and prove their 66 individual tick ceilings, then use
   pooled_le. Proving only hi with the old N does not give that saving.
2. **Inputs versus replay.** The sourceDeck and satSheet arguments
   above concern the defining functions. A computed deck still needs
   the identifications in [Late §§4–5](Uniform2754WorkerThreeLate.md)
   with the actual coefficients, including signed extraction, pooled
   binomial merging, the last-position identity and the terminal level
   ceilings. LateRates.generate(verify=True) checks the two fourth-date
   constructions against one another. This is not a check of every rate
   against the Lean source. The sum-of-four invoice choice proves the
   mathematical disjunction independently of those implementation checks.
3. **Sparse reachability.** State validity must be stated for the
   calculation actually used. At block zero only fine roots with
   incoming false, age 3 and x=y=z=0 are queried. There are no fresh
   positive-degree terms there because num=0. The Python zero shortcut
   for the pooled continuation at block zero would not in general
   implement advance on an arbitrary pool state. No pool state is
   requested there. Later fine calls have h≤10, y=0 at age 1 and
   tags 0 or 2 by shift and Badges.raise. The detailed list has length
   n−h−x, so h+d+x≤n, and the minima in shift keep the next window
   in range. Every positive successor must be found, including pooled
   successors under both switches. Memoization must distinguish block,
   kind and the relevant width at 0 and 1. A zero default is sound only
   after proving the missing coefficient is zero or the row unreachable.
4. **Checker and gates.** The timing probes supply their own inputs.
   The 512-bit coefficient condition is checked for sampled rows only.
   A new packed checker needs a lane bound or exact fallback at every
   product, including packed triangle weights. The unbatched integer
   replay has no such premise. The 66 opening certifications, the low
   whole-cell totals, generated DirectFees and SharedRows and the
   incomplete-ticket proof must be available together for
   [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean).
   Neither the extrapolated two hours nor the absence of stored pages
   establishes the aggregate time, memory or size gates.

## Reproduction

From the repository root with the [replay prerequisites](Uniform2754WorkerThreeLate.md#6-reproduction-and-ledger), run

    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeLate.py --check
    python3 -I -B docs/reduction/scripts/late_direct_referee.py
    python3 -I -B docs/reduction/scripts/late_direct_shared.py
    python3 -I -B docs/reduction/scripts/late_direct_closed.py

The first check reproduced the 22,761 levels, low total and high
targets. The [independent check](scripts/late_direct_referee.py) compares
the normalized fresh rates, 37,700 pair-list cases with distinct test
values for D/2048 and num, and 48,521 pooled degree and cut cases.
It also adds the ledger entries. Those tests supplement the proof
above and do not recompute the rank tables.

The shared run visited 1,413,618 rows, including 27,778 at block 2.
All 66 unquantized comparisons passed. The minimum of
floor(10^6 (N−opening)/N) was **8,201** at width 64, load 20.
The eight- and seven-bit checkpoint minima were 5,144 and 871 ppm,
both at the same cell. Six bits failed at width 64, loads 18–20,
with minimum −4,363 ppm at load 19. The respective high tick sums
were 652,781,403, 654,544,028, 656,565,225 and 660,227,209.
