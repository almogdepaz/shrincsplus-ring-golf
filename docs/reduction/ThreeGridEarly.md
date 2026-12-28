# Early cells and the cost of observations unused by the rank tests

**Paper result at positive replay.** Use both [departure changes](ThreeGridGone.md) and [marked resizing](ThreeGridResize.md). Take rows 0–10, all widths and j=11,15,19,23. These cells are disjoint from [the handoff test](ThreeGridHandoff.md). The equal-owner senders and the other helpers' contacts are physical prefixes in the independent draw model. Their separate active fees arise from the book. On the family below, pooling the other helpers' observations before taking peaks removes almost the entire excess.

| Price on the retained terms | Positive excess over bookings, μG | After row allowances, μG |
|---|---:|---:|
| Original lanes, separate peaks, lower | 545.018988 | 540.552321 |
| Restricted A, separate peaks, lower | 362.550856 | 358.085496 |
| Original lanes, pooled peaks, upper | 6.000483 | 1.536780 |
| Restricted A, pooled peaks, upper | 0.381767 | 0 |

The first two estimates are necessary charges for the stated grid choices. The last two concern a changed comparison for this subset. None gives a lower bound on occurrence. Only the chosen continuation terms and named assignment classes enter the pooled upper. The rest of the book, including other ways of satisfying the rank tests, needs separate treatment. Each row allowance has been used once per alternative here. Do not spend it again on the handoff test in a combined invoice.

Run `python3 -I -B docs/reduction/scripts/three_grid_early.py`. Each block gives i, the four retained prices by j summed across widths, the sum of positive cell excesses taken before that grouping, and the positive remainder after reserve and debits. The block totals give the pooled and restricted flags, total excess and total remainder. Numbers shown are rounded for display. The bounds use exact integer and rational calculations with directed rounding.

| i | Separate lower | Separate restricted lower | Pooled upper | Pooled restricted upper |
|---:|---:|---:|---:|---:|
| 0,1 | 0 | 0 | 0 | 0 |
| 2 | 0.000973 | 0 | 0 | 0 |
| 3 | 0.037771 | 0.015317 | 0 | 0 |
| 4 | 0.327710 | 0.177018 | 0.010426 | 0 |
| 5 | 1.797620 | 1.066309 | 0.056076 | 0 |
| 6 | 7.332538 | 4.553670 | 0.161126 | 0 |
| 7 | 23.848641 | 15.236700 | 0.328418 | 0 |
| 8 | 64.309579 | 41.897335 | 0.477438 | 0 |
| 9 | 147.783500 | 97.713523 | 0.455031 | 0 |
| 10 | 295.113988 | 197.425625 | 0.048265 | 0 |

## 1. Physical prefixes

Write b=j+1, q=i+4, w=16·2ᵏ, N=w·2ᵇ, m=2049. Use [initial](../../src/Uniform2754ChainThreeCarrier.lean) and the zero restart, no extra. The [schedule](../../src/Uniform2754ChainThreeSlots.lean) ends at the miss. Use the three shapes and their imposed helper as in [the direct calculation](ThreeGridDirect.md). Orientation fixes the final target turn to zero. Prefix counts apply equally to the reflected target.

1. Choose l≥1 of the i+1 ordinary helpers, excluding the three roles. They alone have the target owner among those i+1. Pay choose(i+1,l)/wˡ. For these l take the stretch from the start until the first differing turn. Every copy is a physical ranked send and the divergence is a real sibling visit. Require them alone to pass all earlier slots. No divergence at j and all surviving senders fail the rank at j. The joint word calculation is [the handoff calculation](ThreeGridHandoff.md) at zero new arrivals. The final word always has the middle law. Discard zero-survivor states before the final word. Every positive rank event is a set of legal joint digit words.
2. Retain the handoff idle suffixes for a departed helper. Their probability is at least 0.99. Keep active departures only within the last word, using the copying suffix, and all survivors as centered. The departure site v satisfies b−3≤v≤b−1. The active fee is 1/512 of the mass through the visit, with another divisor three only in D. The retained suffix gives a single key at v per trace and cannot visit again. Thus this fee holds for the restricted support in both directions. In the full support a larger peak cannot lower the selected fee.
3. Use the marker geometry of section 2 of the handoff note, with all marker prefixes available independently of the ordinary stretches. Their three probability factors are between floor(N/m)/N and ceil(N/m)/N by prefix counting, also at the one-step-later markers by extension. Use exactly the same shape polynomial, omitting active generation-zero far. The near seed image and imposed helper account for the same powers of two as before. All three active roles have the D discount.
4. For the remaining ordinary helpers take idle with a different owner and terminal site difference outside {0,1,2,1025,1026}. This costs between 0.925 and (w−1)/w since N≥65536. For active use the two terminal choices and the earlier single-child or send alternatives of section 3 of the handoff note. Each has a fixed last observation and a selected quiet suffix. A specified distant site at date t contributes at least

       max(0, floor(w·2ᵗ/m) − [t≥10] ceil(2ᵗ/m)) / (w·2ᵗ).

   The distances are at least 1023, impossible from an equal owner in fewer than ten turns. No absence of later or earlier alignments needs to be imposed other than the quiet extension. The argument excluding visits in the last ten site dates is unchanged, including the negative endpoint of magnitude 1023. Thus a prior visit cannot make these active fees smaller. Take the mean of the a-th power of the total selected rate over the 128 oriented final target octets for a active labels. The rates for idle and other roles used in the bound are uniform in those bits.

The last child at j is chosen consistently with the markers, so at least one sibling child remains uncovered. The helpers in step 4 neither visit nor send there. The markers also neither visit nor send there. The stretch tests therefore imply the actual first miss. Every counted original path has the stated sites by the binary recurrence, and each count is over actual allowed owners and turn strings. In particular the contact observations are genuine. Nothing requires a single deterministic signing key to produce every draw.

The inserted and encoded tickets are comparison devices. Physical feasibility of the entire priced history does not follow from feasibility of the prefix. For instance A on a marked middle role contradicts [honesty](ThreeGridOpening.md). The restricted version removes A for all three roles and the last-word departures. The latter have distance one at v and fewer than eight steps to the end of the next word. A remains possible on other helpers. A site at difference 1024 may send with the appropriate next bit.

## 2. A positive return that has zero physical weight in its assigned lane

Take row 2, six original helpers, j=15, w=16 and shape 2. The target owner and turns are zero. Interpret an integer at site date t as the owner followed by t bits, before reduction modulo 2049.

* One ordinary sender starts at zero, copies through turn 13, takes one at 14 and zero at 15. It visits at 14 and ends at difference 2. Equal rank words to the target suffice through 13. It is idle in the opening.
* The three markers take the integers 1028, 1027 and 1026 at site date 17, with the near outward bit set at 17. Their sites at 16 are 514, 513 and 513. Keep them idle.
* A different-owner helper has prefix 1025+8·2049 at site date 14. It takes one then zero. The alternate at turn 14 reaches the sibling, so this is a real send. Its sites at 15 and 16 are 2 and 4. The send was unnecessary because of the ordinary visit. Put this helper in A.
* The last helper has prefix 1024+32·2049 at 16. This is the silent alternative in B. Both different-owner helpers have owner one. Together the six miss at 15. The imposed carrier is centered.

For K=1,A=1,B=1 keep one survivor at 20 and one return out of the two first-word labels. In [pack_transfer](../../generators/pack_transfer.cpp) use next state (1,1,1,0,0) and choose its one B slot for the return. The continuation factor before prefix charges is

    direct_middle(1,1)[1] · T₂₀(1,1,1,0,0) / 512 ≥ 2.49916·10⁻²².

This is a strictly positive term even with the A restriction on marked labels and late departures. It is **impossible as an honest assigned run**. The A helper was released at site date 15 with bound two. [ageDemand](../../src/Alias29ContactsDemand.lean) excludes Used throughout 16–19. For a [now visit](../../src/Uniform2754ChainRepairPhysicalTiming.lean) in that word, stamp gives a marker of generation g with date+1+g≤20. But [limits](../../src/Alias29PinSite.lean) requires date+1+g≥15+9. This contradicts [near](../../src/Uniform2754ChainRepairPhysicalNear.lean), required by [Lane.honest](../../src/Uniform2754ChainRepairPhysicalPoolView.lean). Thus the physical weight of the specified assignment is exactly zero regardless of the suffix. The original prefix could have other assignments. The analysis does not identify the signer probability of an arbitrary continuation with the replay price.

For this particular send, even a full trace provides a cheaper credit. A send means the complementary turn reached the sibling, so the chosen child is either the target itself or two sites away. A centered landing at 15 followed by a cold landing at 16 would require a visit at 15, excluded by the trace. Thus this entire cold trace has one common site at 15 and is released with bound two. Use the [gone construction](ThreeGridGone.md) at 15 with that common site. It pays at most the normalized prefix mass there divided by 512. For a fixed quiet last turn the fresh rate can instead use half that prefix mass. The more general pooling change below does not require recognizing this special send.


## 3. The credit that removes the excess

In the existing [trace restriction](../../src/Uniform2754ChainThreeTrace.lean), two distinct last observations produce two restricted guides. A fresh lane adds a peak from each even if neither observation is used in a required pass. In step 4 these observations are separated by their last date, child identity or send flag, plus the silent alternative. The chosen suffixes give one terminal site per alternative. Within the alternative all counted prefixes can share a density key in each trace. Idle cardinalities add directly. The lower calculation follows by monotonicity of the rank event for extra offers before j and the explicit miss exclusions at j.

For the comparison fix the equal-owner set among the ordinary helpers. Require the stated rank certificate using only those helpers. At a required pass give the remaining ordinary labels no offers. At the miss one may check their path exclusions before grouping, or drop their tests for an upper on the event. On this branch replace each of their cold restricted guides by **one guide on the union**, with ordinary fresh credit and [exactRate](../../src/Uniform2754ChainThreeTight.lean) at b. Keep idle cardinality on that union. For any fixed key at b its fiber has at most

    ceil(N/m) − floor(2ᵇ/m)

prefixes, by counting all owners then removing the equal owner. This is the pooled rate numerator whatever the number of last observations. The cap also covers the union with the idle alternatives. The fresh credit has the same readiness as for the original basic guide. The new observation map on these labels can be constant since the chosen rank certificate does not query their views. The site filter, owner test, last observations and chosen suffixes only use prefix bits and commute with terminal rotation. No change to the continuation or to a physical helper is necessary.

For the upper on the retained terms use this cap divided by N for each active helper in step 4. Use the upper endpoints for idle and marker counts, including one for a departed suffix. Keep the same sender count, retained lane choices and rank event. In particular do not add active assignments of earlier departures to this comparison. This proves an upper on this restricted calculation after pooling. To apply such a split globally, branch on whether the equal-owner certificate already succeeds. On failure one still needs a cover for the paths requiring other helpers. Merely deleting their observations from the entire schedule would lose such paths.

## 4. Positive continuation and discount factors

Use the empty deficiency mask in every word of [the transfer](../../generators/pack_transfer.cpp). Its marker polynomial has only the constant coefficient. The unrestricted word rank factor is [the direct law](ThreeGridDirect.md), as the second rank variant has no empty mask. Start at 36 with the two direct terminal words and the guard. For a next entry with counts (i,a,u,c,d), select j of u, y of c and v of d as returns. Put r=j+y+v. Accumulate that entry multiplied by

    r! choose(u,j) choose(c,y) choose(d,v) / 3ᵛ

at indices (i,r,a,u−j,c+d−y−v). At current date t=28 or 32 require the last index zero. At 32 merge the fourth index into the third, setting the fourth to zero. For current K,A multiply by the direct transition from K,A to i and by choose(K+A−i,r) divided by 512ʳ, or 256ʳ at 32. The last three indices now give B,C,D. This is the constant-monomial contraction of the three successive sums in the transfer. The group is determined by u+c+d. The degree never increases going forward, so a common simplex through degree 15 suffices. Check the result at 28 against the independent handoff formula for K=1,2 and up to four active labels.

For n active cold labels, m of them marked or departed, fix the number d in D and x in A. In a uniformly allocated composition, the probability of z of the m in D is choose(m,z) choose(n−m,d−z) / choose(n,d). Apply 3^(−z). With the restriction also multiply by choose(n−m−d+z,x) / choose(n−d,x). Sum over z. Multiply by n! as usual to combine allocations and closing factorials. The carrier and near idle factors are included in the shape polynomial. Finally multiply by row weight, unit cap and (q)₃.

All rank cancellations precede rounding. The prefix mesh is 2⁻²⁴⁰ and the continuation mesh is 2⁻³²⁰. Both round down for the separate tests and up for the pooled ones. All intervening additions and multiplications preserve the selected direction.
