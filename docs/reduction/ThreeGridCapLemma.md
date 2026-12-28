# Three-grid cap lemma, stage 1

**Approach.** Bound the physical event first. The elementary relaxation below still needs 91–107 bits of improvement. This measures the weakness of the relaxation, not an excess of the true charge. The useful next bound must retain the path distribution as well as the rank law.

## One atom

Fix row i, n=i+4, date j, width w=16·2^k, shape s and atom p=(e,extra). Take the target and n+1 helpers independently uniform. By [draw](../../src/Alias29ContactsDraw.lean), expose their owners and all 46 turns, including the two terminal directions. The eleven ordinary ranks and terminal rank remain independent across blocks and tickets. Let D be the path-only conditions in [Holds](../../src/Uniform2754ChainThreeAtoms.lean), including the prescribed head, extra turn, three markers and matchesExtra. Reject impossible paths as follows.

* Before j require Direct or Immediate. At j forbid Direct and Immediate, using the original n helpers. After j require Valid with the inserted helper included. Visited, Immediate and Joined are fixed by paths. Where they leave a comparison necessary, record a clause “some helper in L has digit at least the target digit at t”. A forbidden Direct gives a forbidden clause. Resolve constant cases, including empty L.
* Add the [restart tests](../../src/Uniform2754ChainThreeRestart.lean) on the center and non-role helpers. Require all offsets through remaining when e=0, otherwise those strictly before e and forbid the test at e. A direct site hit settles service without a comparison. Keep both sets of tests in the same four-digit block whenever they overlap.

For each block b let A,B be its required and forbidden clause sets. At fixed target rank x define

    q_h(C,x) = #{helper ranks y below radix b satisfying
                 digit_t(y) < digit_t(x) for every c in C with h in L_c} / radix b.

Then the block factor F_b is the uniform mean over x of

    Σ_{U ⊆ A} (−1)^|U| ∏_h q_h(B ∪ U,x).

This follows by expanding the indicators of the required clauses as one minus absence. Intersect all absence tests of one helper before counting its rank. For the [guard](../../src/Alias29ContactsGuard.lean) use the same formula on existential clauses S,T,R,X₀,X₁ with the actual Guard predicates in place of digit comparisons. Average over the 255 terminal ranks with their multiplicities. Write G(C) for requiring all clauses in C. Use G(STR)+G(STX₀X₁)−G(STRX₀X₁). Thus the exact atom probability is the path mean of [D]·G_guard·∏ F_b. Path-only contradictions contribute zero. A closed upper certificate can instead check a rational upper bound for each complete block expression by clearing denominators. An upper bound on each q alone is unsound for negative terms.

## First estimate against the bookings

Set m(t)=ceil(w·2^t/2049)/(w·2^t). At depth t a uniform helper site is a uniform integer below w·2^t reduced modulo 2049 by the doubling recurrence. Each specified oriented marker fixes one residue. With c=j+1+near(s), the head and independent near-helper turn cost 1/(w·2^c·2). The turn is **after** the marker's site. The three roles and optional extra label are distinct. Hence multiply by m(j+1+h) for h=far(s),1,near(s) and, for extra generation a, by m(j+e+1+a). These are per-label probabilities, separate from the stop polynomial.

For this relaxation drop all ordinary tests. Freeze the target and helper prefixes through site j+9, covering all marker conditions. With N=2^(46−j−9), each helper leaf or sibling has atom at most ceil(N/2049)/N by the same recurrence, including the complemented last bit. GuardS alone gives a further factor min(1,2(n+1)ceil(N/2049)/N). This estimate replaces the full guard average above.

Multiply by unitCap and sum eligible shapes with cost and multiplicity as in [the row estimate](ThreeGridRows.md). For these cell charges C, solve Σ_jk max(0,λ C_jk−tripleCell_jk) = reserve + debits per row. The required common reduction −log₂ λ in bits, rounded for display, is

| Rows | In increasing row order |
|---|---|
| 0–4 | 107.49, 106.62, 105.65, 104.80, 104.02 |
| 5–9 | 103.38, 102.74, 102.08, 101.42, 100.77 |
| 10–14 | 100.16, 99.50, 98.88, 98.25, 97.63 |
| 15–19 | 97.00, 96.37, 95.74, 95.13, 94.54 |
| 20–24 | 93.90, 93.29, 92.65, 91.93, 91.09 |

Run `python3 -I -B docs/reduction/scripts/three_grid_head.py`. Largest excess at the solved scale is (25,0) through row 3 and (25,1) thereafter. The script checks the breakpoint equation with rational arithmetic. It does not evaluate the exact rank factors.

**Proof boundary.** [historySum](../../src/Uniform2754ChainThreeAtoms.lean) and [uniformBound](../../src/Uniform2754ChainThreeUniform.lean) permit a direct physical subtotal. An upper bound on its event does not upper-bound a more expensive Menu. To use byAverage, construct a Menu whose averaged grid charge also satisfies the proposed bound, or prove the row implication directly from uniformBound. The open compression step is to sum the path mean without enumerating full paths, preserving the helper sets in each block and the Joined information needed from later sites.

## Pilot with three ordinary blocks and the full guard

Run `python3 -I -B docs/reduction/scripts/three_grid_blocks.py`. The functions `fixed_block` and `fixed_guard` implement the conditional rank means above given clause lists and terminal paths. The pilot instead integrates ranks and selected path segments together. It drops the restart tests, all ordinary blocks except 0, 3 and 10, and all but one necessary ray per Joined test. It uses the exact guard predicate on a dominating distribution. The complete path mean remains open.

Here is log₂(relaxed cell charge / tripleCell), with the usual shape, label, unitCap and row weights. All calculations before the displayed logarithms are rational.

| Row | (25,0) | (25,1) | (24,1) | (24,2) | (27,2) |
|---|---:|---:|---:|---:|---:|
| 0 | +69.61 | +70.35 | +68.50 | +62.21 | +70.32 |
| 12 | +65.08 | +65.75 | +74.89 | +75.43 | +66.61 |
| 24 | +62.47 | +63.12 | +76.20 | +76.66 | +64.54 |

Every pilot exceeds the booking. This gives no lower bound on the physical charge and does not justify a row implication.

### Conditioning in time order

Write p(d)=ceil(2^d/2049)/2^d. Given the initial site, after d fresh turns every site has mass at most p(d). For a positive coverage event, we may increase the probability of each active helper trajectory to a common upper bound if their new total is at most one. Leave the rest on a dummy trajectory hitting nothing. This moves mass from inactive outcomes to active ones. Apply this argument to independent helpers conditional on their full earlier paths, before inclusion-exclusion.

* At dates 0–3 and 12–15, [Direct or Immediate](../../src/Alias29ContactsRepair.lean) requires both child clauses at each date. A visit covers both children. Each child can also be covered by a Pair or a ranked GoodSend. For each subset of the eight clauses, count trajectories hitting a chosen child unconditionally, then count the remaining trajectories by the digit mask for GoodSend. Average the union over the helper rank, raise its **avoidance** probability to n, and sum with signs before averaging over the target rank.
* At date 0 only the target owner can contribute. All child coordinates through depth 5 fit below 2049 since 32w ≤ 2048. Without wraparound, equality of children implies equality of parents, so simultaneous reversal of any target and helper bit preserves the tests. Use target directions zero and helper owner mass 1/w. At date 12, given paths through site 4, each relevant relative start has mass at most p(8). Average all 16 target turn strings. Translation by the target start doubled at each step preserves every test.
* Given paths through site 16, apply p(t−16) to each marker at site t including the optional extra, dropping its further comparison. Condition on the target through the latest needed site. The prescribed head and the additional independent near turn cancel their cost factors as before. Let L be the latest marker depth or the depth after that near turn, whichever is larger. The suffix bound holds uniformly given the paths through L, so it can be multiplied into these earlier estimates.

### Joint final block and guard

For each date t from 40 through 43 start at the target sibling and repeat its last bit to depth 46. Recursing down that ray, Joined implies some helper sends into it at depth t+2 through 46 or visits its endpoint. Keep this disjunction together with GoodSend at t. Include the inserted helper.

Translate the target site at 40 to zero. Give each active helper trajectory mass π/64 where π=max(1/2048,p(40−L)). For each six-bit string invert the recurrence modulo 2049 for every possible hit, including a flip of the last turn for a send. Also include all starts whose site difference δ at 44 satisfies 4δ in −3 through 3 modulo 2049, which includes every possible guard contact by Touches. Deduplicate starts per string. The script checks the total mass constraint and two finite facts over all target prefixes and active trajectories. Only δ=0 can hit both types of test, and there the ordinary flags are independent of the last two helper turns.

For one ordinary subset and target word and prefix, let u count hitting trajectories with rank, and v count those aligned at 44. For a guard subset and fixed terminal target, let h count hits over seven offsets, four terminal turn pairs and 255 ranks, with a counting only aligned hits. The probability one helper avoids both subsets is

    1 − π (u/(64·2025) + h/1020 − v·a/(64·2025·1020)).

Each offset has one inverse start per four-bit helper prefix. The overlap uses independence of the two ranks and the checked invariance under the last two turns at alignment. Raise the whole expression to n+1 before applying the two signed sums, including the three guard terms above. Divide by 16·2025·1020 for the target. The script groups equal count pairs to keep this calculation small.

## Carrying aligned helpers through dates 0–23

Run `python3 -I -B docs/reduction/scripts/three_grid_path.py`. Columns now include **all** dates from zero up to the stated cutoff, with the same joint terminal factor as the pilot. The old pilot skipped dates 4–11 and included 12–15, so compare it to the column ending at 15. Entries are log₂(upper charge / booking).

| Row | Cell | 3 | 7 | 11 | 15 | 19 | 23 |
|---|---|---:|---:|---:|---:|---:|---:|
|0|25,0|81.95|72.55|62.21|52.60|47.80|37.79|
|0|25,1|82.69|72.84|62.37|52.70|47.89|37.87|
|0|24,1|77.84|67.99|57.52|50.85|43.05|34.08|
|0|24,2|71.55|61.31|50.72|43.98|36.17|27.18|
|0|27,2|83.39|73.16|62.56|52.09|47.99|37.97|
|12|25,0|74.09|65.92|57.09|49.62|47.00|39.14|
|12|25,1|74.76|66.21|57.25|49.76|47.14|39.28|
|12|24,1|80.90|72.35|63.39|58.90|53.28|47.41|
|12|24,2|81.44|72.51|63.51|59.01|53.39|47.51|
|12|27,2|76.36|67.44|58.44|50.20|48.31|40.45|
|24|25,0|69.73|62.08|54.28|48.14|46.83|40.28|
|24|25,1|70.38|62.39|54.47|48.32|47.01|40.45|
|24|24,1|80.46|72.48|64.55|61.41|57.09|52.54|
|24|24,2|80.92|72.64|64.69|61.54|57.22|52.67|
|24|27,2|72.53|64.25|56.30|49.41|48.83|42.28|

### Positive path records

Fix the target path. Write Δ for helper minus target site, and σ=1−2b for target turn b. At each date relax Immediate to its child in direction 1−b. In addition to a visit this allows the outer alternative 2Δ at the **next** site equal to 3σ. Direct needs 2Δ at the current site equal to 0 or σ. These statements follow by subtracting the two doubled coordinates modulo 2049.

A live helper has Δ=0. Matching the target turn gives a ranked hit and keeps it live. Divergence gives a free hit and ends the run. An inactive helper may first enter alignment at t via 2Δ=±1 at t−1 (the sign is fixed by the target), followed by one prescribed turn. Alternatively it can give a single Direct hit via 2Δ=σ, half free and half ranked, or the single outer hit above. After divergence or either single hit, 2Δ belongs to ±{2,3,4}. After d further turns, 1 ≤ d ≤ 8, its unreduced value is even with absolute value between 2 and 6·2^d−2. Thus none of 0, ±1, ±3 is possible modulo 2049. There can be at most one such episode per helper in a block.

Use a union bound on **records**, discarding all conditions on an inactive helper between its last recorded exit and the next record. A blank inactive record has weight one. Retain the underlying exit site and time for the argument. No conditioning on a long string of failures is needed. After at least nine steps a prescribed site costs at most 1/512. Before any episode, condition on a different initial owner and use ceil(w·2^t/2049)/((w−1)·2^t). When w·2^t ≤ 1024 even the outer alternative is impossible, since at equality the extreme difference has the wrong sign. Take the larger applicable bound, allowing returns only from site 10 onward. At site zero use the actual binomial owner split.

For a fixed target rank and subset of dates to miss, let a+bz and c+dz enumerate surviving records for live and inactive helpers, with z marking output alignment. For each record exclude the union of all its selected ranked hits, also excluding any selected free hit. From l live helpers use the coefficients of

    (a+bz)^l (c+dz)^(n−l).

Apply inclusion-exclusion and the target average to get the transition. The record weights already upper-bound path masses before imposing rank tests. Coefficients after the signed sum are nonnegative. Carry counts through nine, booking the whole mass of higher counts against success on all subsequent prefix tests. This discarded mass stays below 0.001% of each displayed prefix bound. Round every output mass upward to multiples of 2^−150.

For a marker at T after a prefix ending at site D use min(p(T−D),1/512). To see the second bound, a recorded exit or live boundary at site u ≤ D ≤ 24 is at least g+1 steps before a marker of generation g. At distance d=T−u ≤ 8 its relative site has absolute representative at most 3·2^d−1. The [oriented marker](../../src/Alias29ContactsFrontier.lean) has distance at least 1024−2^(g+1)+1, strictly larger. At longer distances use p(d). For an untouched different owner the initial count bound suffices. The first bound follows by exposing all paths through D. This also works on histories discarded earlier. Markers use distinct labels, and the same reasoning applies to [the extra marker](../../src/Alias29PinReuse.lean).

## Extending the suffix back to date 36

Run `python3 -I -B docs/reduction/scripts/three_grid_suffix.py`. Keep the prefix through date 23. The next table gives gaps in bits using dates 40–43, then 36–43, then the smaller of those two **per shape**. The last column is the share of the 36–43 estimate with exactly one helper aligned at site 44. The script also prints the shares with zero and at least two.

| Row | Cell | From 40 | From 36 | Best | One aligned |
|---|---|---:|---:|---:|---:|
|0|25,0|37.79|36.43|36.43|80.20%|
|0|25,1|37.87|36.50|36.50|80.20%|
|0|24,1|34.08|31.81|31.81|87.61%|
|0|24,2|27.18|24.91|24.91|87.61%|
|0|27,2|37.97|37.51|37.50|82.18%|
|12|25,0|39.14|38.98|38.87|75.71%|
|12|25,1|39.28|39.12|39.00|75.71%|
|12|24,1|47.41|43.12|43.09|81.73%|
|12|24,2|47.51|43.23|43.19|81.73%|
|12|27,2|40.45|41.16|40.45|78.33%|
|24|25,0|40.28|40.85|40.16|72.94%|
|24|25,1|40.45|41.02|40.33|72.94%|
|24|24,1|52.54|46.45|46.42|79.21%|
|24|24,2|52.67|46.58|46.55|79.21%|
|24|27,2|42.28|43.47|42.28|74.73%|

**Stall.** At (27,2) the last two rows gain nothing. At (25,0) and (25,1) the last row gains only 0.12 bit. The principal term has a single aligned helper. Conditioning every label through L allows this helper to have followed the target since site 36 with conditional upper mass 1/16 at L=29 or 1/8 at L=30. The other helpers get free rank comparisons and need only one ray per Joined test. This combination loses much of the benefit of adding dates. The estimates leave dates 24–35 and restart constraints open.

### How the second calculation works

Fix paths through L as above. Separate helpers whose site at 44 touches the target from the rest. Each of the seven touching offsets gets mass p(44−L), padding if necessary. The other class gets weight one with no guard hits. Sum the same guard polynomial with a variable marking aligned helpers. For subset hit counts h,a as above, use the single-helper polynomial

    1 + p(44−L) · (6 − (h−a)/1020 + z · (1−a/1020)).

Extract the coefficient of z^m after powering and summing. This positive split can overcount paths. It permits using unconditional upper bounds on events for the remaining n+1−m labels, since all nonaligned touching helpers can be ignored for ordinary coverage.

To justify that last step, use the same outward ray as before. The script checks all 256 target prefixes by translating site 36 to zero. For a send into ray node x at depth e ≤ 44, enumerate the descendants at 44 of x±1. Contact forces equality at 44 and the send must be the initial ranked edge with the helper taking the target child. Subsequent turns to 44 must then match by uniqueness of the short binary expansion. For e=45 or 46 the descendants of a sent node must all lie between −3 and 6 relative to four times the target site at 44 for contact. The ray fails this condition, also excluding a visit at 46.

Grant all m aligned helpers ranked comparisons starting from the earliest matching run among them. For 36 ≤ t < 44 the probability that this start is at most t under the padded law is bounded by

    min(1, m · p(t−L) / (2^(44−t) · p(44−L))).

Indeed each such label needs the target site at t and the prescribed turns thereafter. Give padding no earlier hits. The terminal ranks and directions are independent of these runs. Use differences of this upper cumulative distribution, completing it at 44, since earlier starts can only increase coverage. Compute the distribution of missed digits in each block by inverting the subset absence probabilities for m independent ranks. Add all dates before the granted start to the missed set.

For the residual helpers let H(U) bound the probability one helper hits every date in U, dropping rank comparisons. Enumerate the earliest ray send, which specifies a site at depth d, a turn, and a choice of subsequent turns. Charge p(d−L)/2^(46−d) per continuation, recording all later hits on that same trajectory. A final visit alone costs p(46−L). Sum over masks containing U and maximize over target prefixes. To cover a nonempty missed set S with r helpers, choose a pivot date in S and a label covering it. Sum r·H(U)·Cover(r−1,S∖U) over U contained in S containing that pivot. This union bound allows every assignment to witnesses. Take the minimum with one and all immediate subset bounds. The code rounds upward on a 2^−100 grid.

## Single aligned helper, joint history from 36 to 44

Run `python3 -I -B docs/reduction/scripts/three_grid_history.py`. Replace only the contribution with one site-44 aligned helper, using the joint law of its terminal run. Keep the other relaxations and the per-shape minimum. The last column deletes the entire single-alignment contribution to gauge the maximum possible improvement from this change alone. **That column is a sensitivity calculation, not a valid upper bound.**

| Row | Cell | Previous | Joint history | Delete term |
|---|---|---:|---:|---:|
|0|25,0|36.43|36.38|34.09|
|0|25,1|36.50|36.45|34.17|
|0|24,1|31.81|31.41|28.79|
|0|24,2|24.91|24.52|21.90|
|0|27,2|37.50|37.37|35.02|
|12|25,0|38.87|38.86|36.94|
|12|25,1|39.00|39.00|37.08|
|12|24,1|43.09|42.81|40.67|
|12|24,2|43.19|42.91|40.78|
|12|27,2|40.45|40.45|38.96|
|24|25,0|40.16|40.15|38.96|
|24|25,1|40.33|40.33|39.14|
|24|24,1|46.42|46.14|44.18|
|24|24,2|46.55|46.27|44.31|
|24|27,2|42.28|42.28|41.43|

On dates 25 and 27 the gain is at most about 0.13 bit. Even the deletion saves less than 2.5 bits there. The other terms alone preclude a ten-bit gain by refining this one history.

### Exact transition for a given release

Fix the helper label. Release it at site R with relative site Δ after its last forced condition. Keep the target and helper turns fresh beyond R for this calculation. All other marker bounds hold uniformly for each target path, as do the residual helper cover bounds. The prefix ends at site 24 before any of the forced turns below. Thus one may first apply those bounds and then integrate this helper and the target jointly.

The state for a helper aligned at 44 is the start of its final matching run, truncated at 36. For 36 ≤ t ≤ 44 set r=2^(t−R). The joint mass of alignment at 44 and a start at or before t is

    #{0 ≤ i,j < r : rΔ+i−j = 0 mod 2049} / (r² · 2^(44−t)).

The numerator counts equality at t. The last factor imposes identical turns thereafter. Two equal sites at t and 44 force matching turns between them since 2^(44−t) < 2049. Differences of consecutive masses therefore give the full distribution needed by the missed-digit recurrence. The script counts the pairs as the circular overlap of two intervals with multiplicities, checking against a sum of triangular counts.

* For a marker of generation g and index x at T, reflect both paths to make the original target turn one. By [orientation](../../src/Alias29Geometry.lean), the release difference is 1024+x−2^g−i for uniform i below 2^g. For the near label the extra prescribed turn is zero after reflection. Double the difference and subtract one fresh target bit, releasing at T+1.
* For the inserted label, [prescribed](../../src/Uniform2754ChainThreeUniform.lean) follows the target through its turn at the stop, then takes g=near(s) reflected zeros. Release at the cut with difference −i for uniform i below 2^g.
* For every unmarked original label release at 24. Its actual difference can depend on the prefix. Use Δ=0 as an upper envelope since the circular overlap is maximal at zero shift. This is the remaining relaxation for the selected label.

In the guard polynomial the single-alignment coefficient sums equally weighted choices of the aligned label. Divide out its padded mass p(44−L) and replace it by the average run masses over labels, multiplying each by the residual cover estimate for that run start. Earlier starts can only lower the missed set, so the cumulative upper envelope suffices. No rank independence across digits within a block is assumed.
