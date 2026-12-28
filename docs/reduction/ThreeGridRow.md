# Row 10 across all stopping policies

With the [five changes](ThreeGridChanges.md), the 72 active row-10 cells require at least **317406883079 ticks** (73.90204888 μG) against 261920586116 ticks (60.98313865 μG) booked. Redistribution within the row leaves a deficit of at least 55486296963 ticks. This is a paper lower bound on the proof price alone. It uses direct passes, no pair witnesses, and only eligible zero-restart atoms without an extra. No row reserve or other debit has been applied.

Run `python3 -I -B docs/reduction/scripts/three_grid_row.py` with the [word multiplier setup](ThreeGridMany.md). Each cell prints date, width index, lower ticks, booking and running lower in μG. The total floors after summing. Grouped values below are rounded for display.

| Aligned cut b | Lower μG | Booking μG |
|---:|---:|---:|
|4|0|0.00117|
|8|11.82846|6.42080|
|12|25.84261|16.52051|
|16|14.96231|11.26365|
|20|10.04593|8.74197|
|24|5.94690|6.92779|
|28|5.27583|11.10724|

## Direct prefixes

Use the [pilot](ThreeGridPilot.md) with the following modifications. Put t=j+1, w=16·2^index, F=7−index, m=2049, c(n)=⌈n/m⌉. For each eligible shape independently delete deficient target heads for both alias signs at v from F through min(F+3,j). Each sign costs at most c(N)(mc(N)−N)/N with N=w·2^v. Use the ceiling on these dates, floor elsewhere, removing the equal-owner ceiling from v=11 and earlier aliases from F through v−10. Divide by (w−1)·2^v. First arrivals before F are impossible. Retain the same four complete words of delay before reusing a label. The recycled minima in the pilot apply unchanged, extending through 27.

Sample the markers at the boundary f=max(0,4⌊(t−13)/4⌋). If f>0 use the pilot sampling weights with the following individual rates for unused and departed labels respectively.

    [floor(w·2^t/m) − c(2^t) − Σ_{v=F}^{f−1} 2c(w·2^v)c(2^(t−v))]₊ / ((w−1)·2^t)
    floor(2^(t−f)/m) / 2^(t−f)

For f=0 take eleven ordinary originals from the start and three unconditional markers. Use floor(w·2^t/m)/(w·2^t) per marker. For F≤t≤F+3 use the ceiling instead, deleting at most twelve further deficient sets at t by the same formula. Indeed for each role there are at most two preimages at t in either orientation. This deletion uses target turns only through j. Split the generation-one mass over its two suffix choices. As in [Handoff §2](ThreeGridHandoff.md), the common marker key suffices for each trace. The near image uses one prefix rank per old code. The relative active rates are 6/1024 for middle and generation-one far, zero retained for generation-zero far, and 2^(g+1)/512 for near generation g. Keep the D discount on all three.

At j disallow visits and require all original bids to fail. From t to b−1 require direct restarted passes. The carrier starts centered at t. With lag b−t its fixed prefix costs 1/(w·2^min(b,t+g)). The grant and near idle factor leave 2^max(0,g−lag). If the fixed first carrier turn is visible, average it against the independent target turn at t. All other bounds are uniform in these later target turns. Thus in the final word the carrier uses the ordinary copy-or-depart polynomial from t, including the surviving center at b. The [marker geometry](ThreeGridDirect.md) check uses only the lag and shape. Any uncounted direct successes outside j can be ignored. In particular no original marker is needed after j.

## Cold labels

For a recent exit at site u write r=b−u. Keep idle 0.996. If t−u≥10 remove the three forbidden differences at t, otherwise a departure before the miss is too close to return to alignment or an alias by j. For r≥10 remove alignment at b as well. The total loss is at most 4/1024. For shorter gaps nonzero differences of magnitude one or two stay off center. Keep the pilot copy suffix at r≤8, including r=0, at 1/512 through r=3 and 1/1536 thereafter. Deny A even where optional and discount D by another three. No copied departure before j can offer at j in this range.

For a still unused different owner take idle one less the union of both alias sites from F through b−1. For a recycled label now available, its exit is at least sixteen turns before b. Remove both eligible alias sites on 19…b−1 and alignment at j and b. These cover all direct offers at j when j≥19. For j<19 there is no earlier eligible return, so instead remove the three forbidden differences at t and alignment at b. At most twenty sites at gaps at least thirteen cost at most 20c(2^13)/2^13.

For active available labels use the pilot single cold key at b. For an unused different owner start with the floor at b less the equal-owner ceiling from b=11, subtracting the four-site exclusions from F through b−9. Before F a projected outer flag would need distance at least 1023. At equality the two extreme prefixes have the wrong last turn for that sign. For recycled labels take the minimum over all possible exits u≤b−16 of the pilot floor less its four-site loss through b−9. These keys have no recent flag. Use the smaller of the two available-label rates separately for idle and active. The pilot disjointness and common-key arguments apply within each projected trace.

For g active labels denied A and n unrestricted actives, assign d to D, of which u are restricted, and a to A. Each split of the rest between B and C gets

    (g+n)! choose(g,u) choose(n,d−u) choose(n−d+u,a)
          / (3^u choose(g+n,d) choose(g+n−d,a)).

Sum over u. This is uniform assignment followed by the lane factorials. Multiply by the ordered role count, unit cap and row weight once per shape.

## Forward calculation

Apply the [forced-record argument](ThreeGridForced.md) at every block, separately per shape. Drop all source and next degrees above ten and all masks with k+a+d>10 for k centers, a fresh runs and d holes. The actual label count and policy parameters remain those for fifteen. For next census (i,A,B,C,D) choose j,u,v from B,C,D respectively, h=j+u+v, e=k+a−i. With p direct records among the d holes, use the incoming weight

    W(k,a+p,A,B−j,C+D−u−v)

moving B−j into the third coordinate at 32. Multiply by

    h! choose(B,j) choose(C,u) choose(D,v) / 3^v
       · Σ_r choose(p,r) choose(e,h−r) / (512^r L^(h−r))

with L=256 at 32 and 512 elsewhere. The extra lanes follow [Empty §1](ThreeGridEmpty.md) by allocating the h returns among B,C,D and the remaining dark labels as there. The subset of direct names for return distinguishes strips. The lane allocations themselves are counted only by the rolling coefficient. Sum over j,u,v **before** minimizing over p from zero to d. Then multiply by the run and rank coefficients, sum and proceed to the next block. The terminal uses the complete endTable through degree ten.

The prefix rounds down on the pilot mesh. The [forward multiplier](scripts/three_grid_forward.cpp) reads positive rational coefficients rounded down to at most 53 significant bits as integer significands and binary exponents. It uses downward IEEE arithmetic with contraction disabled. All operations on prices are nonnegative addition, multiplication, division by positive constants, binary scaling and minimum. The script independently contracts a dense degree-three example through all eight blocks with exact fractions and checks the direction and relative error below 10⁻¹⁰.
