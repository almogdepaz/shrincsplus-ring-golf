# The original three-grid price exceeds three cubic bookings at the replay continuation

**Paper calculation with rational checks.** Use the unrestricted cold options of [Opening](../../src/Uniform2754ChainThreeOpening.lean) and evaluate the grid at the positive replay polynomial. A single census already costs more than tripleCell on row zero at (25,0), (25,1) and (27,2). At (27,2) even the terms without returns cost over 2.79 times the booking. The obstruction concerns this particular proof budget. It gives no lower bound on actual occurrence, on arbitrary admissible Menus, or on a book that removes the near endpoint's fresh option.

Run `python3 -I -B docs/reduction/scripts/three_grid_direct.py` from the repository root. Use `--exact` for fractions. After i,j,k the columns are booking/L, T*, L·T₀/booking and L·T*/booking, printed in log₂ by default. L is the improved prefix lower bound below. T₀ here allows every direct departure without returns. T* also allows up to four returns. The script asserts the three strict inequalities before rounding. The final column is

| Row | (25,0) | (25,1) | (24,1) | (24,2) | (27,2) |
|---|---:|---:|---:|---:|---:|
|0|0.115|0.139|−6.168|−13.239|2.504|
|12|−97.203|−96.969|−98.366|−98.321|−94.764|
|24|−200.210|−199.965|−202.381|−202.323|−197.402|

Negative entries are inconclusive. In row zero the log₂ break-even values of T₂₈ for the three cubic cells are −38.35580, −38.37940 and −41.63408. The corresponding log₂ T* values are −38.24082, −38.24082 and −39.13042.

## Enlarging the prefix family

Use [the section 8 witness](ThreeGridPriceSoundness.md) with b=28, t=j+1, lag=b−t, K=1+[j=27], A=q−1−K and no B,C,D. Keep the selected centered label, quiet labels, rank factor Rⱼ and A! as there. Sum over all three shapes with (far generation, near generation) equal to (0,1), (1,0), (1,1). The grant factor is w·2^(t+1+near generation). Take all target heads. If bit j is one, exchange turns and negate relative differences locally so the target takes zero at j. Prefix floor counts work for either orientation and each fixed owner.

For a marker of generation g and index v its site relative to 2^g times the target site at t is

    z = 2·2^g − 1 − 1024 − v mod 2049.

Use v=0,1,2^g for far, middle and near respectively, with middle generation one. For each helper suffix a of length g the preimage difference is (z−a)/2^g modulo 2049. The script checks that none visits or sends at j, their combined children miss at least one sibling child, and the allowed continuations through b are cold. Near takes the required outward turn after its marker. For far and middle keep all idle prefixes to the marker and every suffix thereafter, giving each at least

    I(g) = floor(w·2^(t+g)/2049) / (w·2^(t+g)).

For near, fix a preimage, the remaining turns and one common suffix, giving at least floor(w·2^t/2049)/(w·2^b) as in section 8. We may average this lower-bound argument over the preimages. Each choice separately gives a lower bound by the peak within each trace.

The inserted label contributes 1/(w·2^b) per distinct retained trace. For lag zero keep the centered trace. Otherwise follow up to a first departure and then fix the tail. The first sibling visit distinguishes the traces, and after departure the difference cannot wrap back in these few turns. With near generation zero there are lag choices. With generation one the first turn is forced. Half of targets give one immediate departure and half permit lag−1 later choices. These averages depend only on target turns from t onwards.

## Early visits by a marked label

The largest gain comes from the [original slots](../../src/Uniform2754ChainThreeSlots.lean) before j. Pick one marker helper with the same owner as the target, matching its first d turns, then taking the opposite turn, for 8 ≤ d < 20. Up to d either it or the selected centered label can send. At d the visit is free. After d require the old rank tests. All these rank events contain the baseline event. Define gain(d) to be the ratio of the new probability to Rⱼ minus one. For each earlier complete word use the two-sender success probability divided by the one-sender probability. In the departure word use two senders before the visit, no test at the visit, and only the selected sender afterwards. Multiply across words before subtracting one. The script uses inclusion-exclusion within a word to keep all digit dependence.

To count these histories set W=2^(t+g−d). In oriented coordinates the target suffix to t shifted left by g is uniform on multiples of 2^(g+1) below W, since bit j is zero. Call it y. The helper suffix to its marker must be congruent to y+z modulo 2049 and lie in the half of [0,W) opposite y. These conditions are sufficient because their starting sites at d coincide. Average the number of such integers over y, multiply by gain(d), sum over d and divide by w·2^(t+g). Call the result E(g,v). The departure dates give disjoint seed sets. For near averaging over the 2^g preimages introduces exactly the same denominator once the common factor 2^(−lag) is removed.

To avoid double counting rank improvements give priority to far, then middle, then near. When using a later helper exclude earlier ones with target owner and eight matching turns. Their excluded normalized masses are at most

    J(g) = ceil(2^(t+g−8)/2049) / (w·2^(t+g)).

This bound holds pointwise in the head by counting the unconstrained remaining suffixes to the marker. Write F,M for I of far and middle, F′,M′ for those values minus J, and N=I(0). Replace the product F·M in the baseline by

    F·M + E_far·M + F′·E_middle + F′·M′·E_near/N.

The near baseline N·2^(−lag) is still outside this expression. All unused helper counts are uniform lower bounds, so no independence between their endpoint conditions after averaging is needed. Equivalently, within every fixed tuple of traces first lower bound the active peak by a common key, then sum over the retained seed tuples. This permits the disjoint partition even if different seeds have identical traces.

## Direct continuation

Use the empty deficiency mask in each word, the constant marker term, and no more than four returns in total. These are positive summands after recombining inclusion-exclusion. The source formulas are in `backward_u12_direct.py`, `multi_deep_block.py`, `pack_rank.py`, `pack_transfer.cpp`, `pack_rank_terminal.py` and `backward_u12_full.py` on `bramcohen/shrincs-golf`. The script uses [the alphabet](../../src/Alias29Alphabet.lean) directly.

Fix a target word and a subset S of slots where success is forbidden. Let P(h,j) be the probability that one helper avoids ranked successes on S in [h,j). With z marking survivors, define

    V(h) = Σ_{h≤j<4, j∉S} 2^(h−j−1) P(h,j) + z·2^(h−4) P(h,4)
    U = Σ_{0≤j<4} ([j∉S] + P(j,j+1) + V(j+1))/2.

V describes an aligned helper until its first visit or word end. U sums a fresh role's free visit, ranked singleton and aligned continuation alternatives. Average V(0)^K U^A/A! over target words and sum over S with sign (−1)^|S|. Call coefficient i of the result D(K,A,i), using the middle law at 28 and last law at 32,36,40. As a check, for S empty the two polynomials are (15+z)/16 and (81+15z)/16. Integer packing uses a lane wider than the sum of absolute contributions after clearing denominators.

For i survivors and h fresh roles define G(i,h) by summing over u aligned contributors with u≤i and u+h≤4. For each signed guard atom (b,a) with weight c, add

    choose(i,u) c (1020−a)^u (6120−b+a)^h / (1020^(1+u+h) h!).

Here a counts aligned hits and b counts hits across all seven offsets, as in [guard_polynomial](scripts/three_grid_blocks.py). Set V₀(i,h)=G(i,h) and take two last-word steps

    Vₙ₊₁(i,h) = Σ_{p≤h,k} D_last(i,p,k) Vₙ(k,h−p).

Finally sum the following over i,k and r≤K+A−i, s≤i−k with r+s≤4, using falling factorials.

    D_middle(K,A,i) · (K+A−i)ᵣ / 512^r · D_last(i,0,k)
      · choose(i−k,s) · (r+s)ₛ / 256^s · V₂(k,r+s).

At 28 choose r departures to return, with r! from the transfer, leaving state (i,0,r,0,0) at 32. At 32 choose s further departures. Assigning s of r+s terminal roles contributes choose(r+s,s)·s!. This gives T*. Taking r=s=0 gives T₀. Larger return counts and all nonempty deficiency masks are unnecessary for the three strict comparisons.
