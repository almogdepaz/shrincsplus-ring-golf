# Handoffs and cold contacts after both departure changes

At the positive replay, **one cell still exhausts the row allowance on rows 7–10** after [marked resizing](ThreeGridResize.md) and [both departure changes](ThreeGridGone.md). Use the original [lane options](../../src/Uniform2754ChainThreeOpening.lean) with the full [trace](../../src/Uniform2754ChainThreeTrace.lean). The price depends on distinguishing a helper that covered just one child even when the observation was unnecessary for service. Coarser records could change this calculation. This is a lower bound on a proof price only.

Run `python3 -I -B docs/reduction/scripts/three_grid_handoff.py`. This uses the same local GMP word multiplier as [the upper calculation](ThreeGridMany.md), with new inputs and directed rounding. Fix (j,k)=(27,0). One tick is 2⁻³² μG. The script prints row, booking, lower contributions for K=1,2,3, summed lower and lower residual, upper and upper residual in μG, then the last three columns below in ticks. Residual means price minus booking, reserve and all three debits. The lower tick is floored and upper tick rounded up.

| i | Lower μG | Upper μG | Lower ticks | Upper ticks | Extra ticks at upper |
|---:|---:|---:|---:|---:|---:|
| 0 | 2.414596e−7 | 2.788306e−7 | 1037 | 1198 | 0 |
| 1 | 0.000033824 | 0.000040084 | 145272 | 172161 | 0 |
| 2 | 0.000557108 | 0.000676319 | 2392758 | 2904768 | 0 |
| 3 | 0.004673077 | 0.005809720 | 20070711 | 24952559 | 0 |
| 4 | 0.025843568 | 0.032894588 | 110997278 | 141281182 | 0 |
| 5 | 0.105525025 | 0.137474590 | 453226532 | 590448869 | 0 |
| 6 | 0.339199179 | 0.452159063 | 1456849379 | 1942008389 | 421349179 |
| 7 | 0.894658234 | 1.219943378 | 3842527856 | 5239616911 | 1914780422 |
| 8 | 1.993344561 | 2.779657960 | 8561349697 | 11938540032 | 5515528733 |
| 9 | 3.833527879 | 5.465366558 | 16464876870 | 23473570629 | 12428589994 |
| 10 | 6.470554827 | 9.428973692 | 27790821368 | 40497133642 | 23636945809 |

Rows 0–5 can carry this family alone. Row 6 remains undecided. On rows 7–10 the lower residuals are respectively 0.120534, 0.497871, 1.261918 and 2.544986 μG. On row 10 even K=2 alone costs at least 4.52847 μG against 3.92557 available. Covering the upper column using the entire row allowances requires **43,917,194,137 further ticks**, about 10.225269 μG. No allowance can be used twice. The upper column covers only the restricted sum defined below. A separate estimate is needed for omitted rank successes, lane assignments, continuations and other cells.

**Physical meaning.** Every retained original prefix and successful rank alternative is realized by actual owner, turn and word choices in the independent [draw](../../src/Alias29ContactsDraw.lean) model. In particular an alignment from a different owner uses a real predecessor and a forced turn. The calculation does not assert existence of a signing key producing an entire prescribed set of draws. Also the inserted helper and encoded dormant seed belong to the comparison. The full priced histories need not be physical signer histories. For example the sum includes A for marked middle even though physical honesty excludes that assignment by [the opening argument](ThreeGridOpening.md). The positive continuation terms carry no assertion of simultaneous physical realizability.

## 1. Disjoint paths for the rank tests

Write m=2049, q=i+4 and N=16·2²⁸. Fix the target owner and turns. Complement turns and negate differences when necessary to orient turn 27 to zero. All interval counts below hold in both orientations. Use all shapes, zero restart and no extra, as in [the direct calculation](ThreeGridDirect.md). For each original helper track at most one stretch of alignment with the target.

* An equal owner starts at site date 0 with probability 1/16.
* A different owner may start at the first aligned site p among dates 9 through 27. Keep only arrivals from a nonaligned parent at t=p−1. The helper takes the opposite target turn to align, so twice the parent difference is ±1 modulo m. For a specified site at t, the 16·2ᵗ possible prefixes form a consecutive interval before reduction. Exclude equal owners and any earlier alignment from date 9 on. A prior alignment cannot reach this parent in ten or fewer steps, since its distance is 1024. With c(n)=ceil(n/m), the retained probability including the turn is at least P(t,t−11)/2, where

      P(t,l) = (floor(16·2ᵗ/m) − c(2ᵗ) − Σ_{p=9}^l c(16·2ᵖ)c(2^(t−p))) / (16·2ᵗ).

* While aligned, the helper either copies a turn and offers a ranked send or diverges and visits the sibling for free. The first divergence ends its stretch permanently in this calculation. At 27 disallow divergence and require every surviving sender to fail the rank test. Demand service at each earlier slot using only these stretches. This allows a new arrival to take over from an earlier sender. Ignored observations can only help before 27. The exclusions below ensure the [miss](../../src/Uniform2754ChainThreeSlots.lean) itself.

For an ordinary departure at d≤26 retain 99/100 of the remaining suffix mass for idle. With r=27−d remaining turns and r≥10 exclude terminal differences 0,1,2,1025,1026 at cost at most 5c(2ʳ)/2ʳ. For smaller r the script checks all suffixes for coldness, absence of visit and send, and no coverage of either child. For d≥24 also allow each active lane A,B,C at 1/512 of the mass through the visit. Fix all remaining turns to copy the target. The sibling at d+1 and this suffix give one key per trace at d+1. At 28 they still give a common key, with normalization factor 2^(−r)≥1/512. Thus either choice of credit pays enough. There is no distant discount through 36. A surviving centered helper pays its whole prefix mass at 28 since the site is fixed. All these counts use free suffixes beyond the key dates.

## 2. Sampling the three markers

At site date 12 sample the three roles uniformly without replacement among the q labels. Equivalently average the fixed ordered assignment over permutations of labels in the symmetric count. Use only labels already departed or still unused. If E have departed and U are unused, the weight for b departed roles is

    choose(E,b) choose(U,3−b) / choose(q,3).

An exited label through date 12 has at least 16 turns left to its marker at 28 or 29. Use floor(2ʳ/m)/2ʳ ≥ (31/32)/m for the r free turns. The earlier 99/100 factor is simply retained as slack on this branch. No restriction on the marker's terminal site is inherited from the ordinary idle calculation. For an unused label the bound P(t,11) at marker date t is at least 0.93/m. This excludes all previously counted starts. Remove these three labels before continuing the stretch count.

By the direct geometry the three roles are cold, neither send nor visit at 27 and together cover at most one child there. A marked far or middle prefix fixes its site at its marker date. All retained prefixes in a trace can therefore use the same key with any one fixed subsequent suffix. Keep middle active at 6/1024 relative to its marker mass and far at the same rate for shapes 1 and 2 only. These are the generation-one returned fees. Both idle factors are one. For near with generation g the idle factor is 1/2 from the forced turn. The image uses one common key at 28 for all retained prefixes within a trace, taking the forced path then one common suffix. Its active factor relative to the mass at 28+g is 2^g/512. Its ratio to idle is 2^(g+1)/512.

The imposed centered label contributes 1/N at 28. The grant is N·2^(g+1). Together with the near idle factor this leaves 2^g. Multiply by the three linear polynomials with constant term one and active coefficients from the preceding paragraph relative to idle, then sum over shapes. The coefficients in increasing degree are 5, 21/256, 111/262144 and 45/67108864.

## 3. Helpers that never enter the stretch count

For idle take different owners, no alignment on dates 9 through 27, and none of the five forbidden terminal differences. The union bound in geometry gives at least 0.925. For active use the following alternatives, separated by their last observation. Write Δᵤ for the site difference after turn u−1 and σ for 1 minus twice that target turn. Choose any one successful extension in the test below, consistently for each target.

* Take Δ₂₈=1024. It is silent on the last eight turns. Any visit, send or child contact there would have initial distance at most 2 or twice the difference equal to ±1 or ±3. After one through seven further steps the distance is at most 383. The terminal site itself gives no observation.
* Take one of Δ₂₈=1025 or 1026, choosing the child already covered by a marker if one exists and either fixed child otherwise. Require the same choice on all such labels. Thus the miss is preserved.
* For h=1,…,7 and u=28−h, choose Δᵤ=1025σ or 1026σ. These cover different single children. Also allow a send from an unaligned parent with 2Δᵤ₋₁=σ and the opposite target turn, giving Δᵤ=2σ. For each alternative require an h-turn extension silent and nonaligned at every later date. The function extension checks this directly using the child law. For target turn b and helper turn a the new difference z is forbidden if it is zero, 1−2b, or 1−2b+2a−1, or if 2z is 1−2b or 3(1−2b) modulo m.

Each specified distant site at date t has distance at least 1023. A prior alignment within ten steps is impossible. Hence each has probability at least P(t,t−11) ≥ 0.93/m with different owner and no earlier alignment on dates from 9. The h fixed turns cost 2^(−h), and the send costs another half. The send site is itself nonaligned. Each alternative fixes a single terminal site, hence a common key with fixed suffix. For each oriented eight-bit target ending in zero add the corresponding factors, including one each for the first two alternatives. The resulting score has mean 255/64. For a active labels **average the a-th power of the same score**. The other counts used in the bounds are uniform in the target turns.

The last eight turns distinguish all these choices by the final observation and its kind. No visit at site date v≥19 is possible. Indeed even from a visit at 19, after nine steps the distance is at most 1023, insufficient for 1024 or 1025 at 28. For the terminal 1026 the distance is 1023. Equality would require all subsequent target turns one on the negative side, contrary to the final zero. All earlier selected distant sites have at most eight intervening steps. Later extensions have no visits by construction.

An earlier visit v≤18 does not trigger a cheaper charge. For a common key at 28 all prefixes in its fiber have the same site at v. For each prefix through v at most c(2^(28−v)) extensions reach the terminal site. Equivalently its normalized peak at 28 is at most c(2^(28−v))/2^(28−v) times the peak at v, strictly below 1/512 times that peak for a nonempty fiber. This uses the common suffix key at v separately for each extension. Thus the fresh charge remains available at full value.

## 4. What the two directions price

Restrict the sum to these stretches, the stated rank event, the sampled roles and these unused alternatives. Retain only the specified seed subsets when measuring each peak. For late active departures use the copying suffix through 28. For an unused active alternative take the first successful extension, or none if the test fails. Idle departures use the five exclusions for r≥10 and all suffixes otherwise. For the earlier marked departures use the marker condition alone following the exit. Take first arrivals from a different owner only if they meet the stated nonalignment conditions. The restricted rank event requires exactly the indicated successes and failures of the stretch senders, allowing all comparisons not tested.

To see that this gives a lower bound on the book, hold the full traces and lanes fixed. Idle prefix counts are additive over disjoint seed sets. The first arrival and first departure are determined by the seed. For an active late departure the last visit date is visible, separating it from all unused active alternatives. At that date the copying choice fixes a common key across all earlier arrival choices, both at departure and at 28. Similarly each marked role uses one common key at its marker, or at 28 in the image. Centered labels have one terminal site. Unused active alternatives with distinct keys have distinct traces. Thus within each trace **one key suffices** for the added contributions. This avoids adding maxima at different keys. The same disjoint count holds at each fixed rank draw, since the restricted success condition implies the full schedule and is tested once per stretch list. Taking the rank average afterwards preserves the bound.

For the upper on this restricted sum replace the two P bounds by

    (c(16·2ᵗ) − floor(2ᵗ/m)) / (16·2ᵗ).

For t from 20 through 29 this is at most 0.938/m. Use 15/16 for unused idle, one for ordinary idle suffixes and (33/32)/m for a marker at least 16 turns after exit. The lower uses 31/32 there. For active late departures the restricted peak with copying suffix at the visit has exactly the counted prefix mass. Its fresh price is higher, so both directions use 1/512. No other suffix or rank event has been added to this subtotal. These comparisons give no upper on a whole unrestricted trace merely because it contains one of the selected paths.

## 5. Word and continuation arithmetic

The states are live count, unused count and active departures. Initialize l≥1 equal owners with choose(q,l)/16ˡ. The other owners are charged when used. Choose the names starting in each word among the unused by a binomial coefficient. Use [the rank inclusion-exclusion](ThreeGridCapLemma.md) with a forced pass on every departure, required service on earlier slots and a forbidden ranked success at 27. Take the actual target word law, including the correlations among digits. The unit third factor in triples is the identity in the [GMP multiplier](scripts/three_grid_words.cpp). Round only the nonnegative word coefficients after cancellation, on a 2⁻²⁴⁰ mesh.

At 28 take K equal to one plus the surviving count, retaining K≤3. Choose the active unused labels by a binomial coefficient. Keep up to seven active nonmarker cold labels, then multiply by the marker polynomial. Use only lanes A,B,C. For n active labels their identical rates within each label give n! for every color composition after closing factorials. Use the [direct replay with returns](ThreeGridCombined.md), replacing the initial 1 by K in the middle word and in the first return count. All terms have degree at most q+1 and K=1 is checked against the earlier calculation. Finally multiply by row weight, unit cap and (q)₃/m³. The factor m⁻³ accounts for the marker denominators set aside at the sampling step.

## 6. Row 6 and first-word restrictions

**Update to the original interval.** Row 6 also exceeds the allowance with the original lane options. This changes none of the upper ticks above. Run the same script with `--restrict`. It gives lower and upper residual pairs for each of four alternative tests. Rows 0–5 fit in all four tests. The following are residuals in μG, rounded for display.

| Row | Original | Remove A from three roles | Also remove A from late departures | Remove all cold A |
|---:|---:|---:|---:|---:|
| 6 | [0.02743, 0.09810] | [−0.08990, −0.04107] | [−0.09981, −0.05281] | [−0.16823, −0.13333] |
| 7 | [0.24039, 0.44582] | [−0.06668, 0.07627] | [−0.09309, 0.04452] | [−0.30313, −0.20635] |
| 8 | [0.78298, 1.28418] | [0.10384, 0.45489] | [0.04443, 0.38243] | [−0.48617, −0.26068] |
| 9 | [1.84419, 2.89376] | [0.54714, 1.28683] | [0.43192, 1.14424] | [−0.70313, −0.25184] |
| 10 | [3.58389, 5.50341] | [1.40902, 2.76971] | [1.21302, 2.52365] | [−0.88737, −0.09785] |

To sharpen the lower, omit the equal-owner subtraction in the arrival count at parent dates t≤10. From an equal owner the maximum distance is 2ᵗ−1, below the required 1024. Use the actual suffix lower 1−5c(2ʳ)/2ʳ for r≥10 and one for smaller r. Take 0.92578 for unused idle, 0.9331/m for unused distant sites and 0.936/m for unused markers, checked by the same bounds.

For n active cold labels with z forbidden in A, multiply the summand for A=a by choose(n−z,a)/choose(n,a). In the second test use the three roles as in [the proposed opening](ThreeGridOpening.md) with the dormant image. The third additionally excludes the departures at d≥24. They have distance one at d+1≥25, so even the end of the first word at 32 is less than eight steps away. Apply ageDemand and the same first-word honesty test. **Even this restriction leaves an excess on rows 8–10.** The fourth column is a sensitivity test only. A helper with difference 1024 at 28 can give direct service at 28 for a suitable target bit. Deleting all cold A would require a separate justification.
