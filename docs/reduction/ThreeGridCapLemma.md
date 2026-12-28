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
