# A direct-service pilot after all five changes

Take row 10, j=27, width 16, with [all five changes](ThreeGridChanges.md). The only eligible atom per shape is zero restart without an extra. This calculation fixes the plan W to none everywhere. It uses **no** two-child service. With either full band enumeration or the half-scale stopping policy the booking is already insufficient for this cell, independently of any upper relaxation. This is a proof-price comparison. It neither spends the row allowance nor establishes a signer cost.

Run `python3 -I -B docs/reduction/scripts/three_grid_pilot.py`. The script sums positive subfamilies with downward rounding and uses exact continuations. Each column uses one fixed rule for all three shapes.

| Continuation | Ticks, rounded down | μG |
|---|---:|---:|
| Booking | 9245999665 | 2.15275205 |
| Empty masks through 32, complete endTable | 7457991625 | 1.73644899 |
| Scale 1/2 | 9840149287 | 2.29108829 |
| Full bands | 9913483338 | 2.30816271 |

The latter two are lower bounds at the specific [supply tables](ThreeGridStopping.md). Only the empty row follows for arbitrary valid BinBound by [the ribbon argument](ThreeGridEmpty.md). The gap in one cell need not defeat the sum test. No inference that another policy fails is required.

## 1. A uniform lower on arrivals

Write m=2049, c(n)=⌈n/m⌉. A helper at difference Δ before turn t is at an alias when 2Δ=±1 modulo m. Write σ for one minus twice the target turn. At sign σ take either a visit or a ranked send, each with half the site mass. At sign −σ take only the turn aligning at t+1, again with half. An aligned helper copies up to its first departure, sending at copies and visiting on departure. Pass slots 0 through 26 by these direct alternatives. At 27 aligned helpers must copy and fail the rank test. All other original helpers must have no direct offer at 27.

For initially different owners seek the first alias from 7 onwards. Earlier ones are impossible by distance. With N=16·2^t the unrestricted helper prefix is uniform on a length-N interval. At 7≤t≤10 we may replace floor(N/m) by c(N) for **both** alias sites after a small deletion of target heads. For each sign there are c(N)m−N deficient residues, each possible for at most c(N) unrolled target prefixes. This uses the uniform width-16 root in [OwnerCode](../../src/Uniform2754CompleteQuotientBins.lean). The sum of the two-sign deletion bounds through 10 is 15/1024. Keep a common set of mass at least 1009/1024 for all helpers. Equal owners cannot reach the sites through 10.

After an alias the difference at the next site is at most two in magnitude. Within nine steps of the alias even the largest possible magnitude is 3·256−1. Excluding earlier aliases therefore costs at most

    Σ_{v=7}^{t−10} 2 c(16·2^v) c(2^(t−v))

prefixes. Subtract this from c(N) at the early dates above and from floor(N/m)−c(2^t) later, truncate at zero and divide by 15·2^t. This is conditional on a different owner, already charged at initialization.

## 2. Let departed labels return

Initialize fourteen originals with l≥1 aligned, at mass choose(14,l)15^(14−l)/16^14. Track the aligned count, available inactive count, active cold exits already priced, and four successive counts of other exits. A departure no longer helps until four **complete subsequent words** have elapsed. At that point the label may enter the available pool again. This delay is a restriction for the lower calculation. The oldest exit count is added to availability **after** each word and the new exits appended. Singletons count as exits. At a boundary d a new alignment at d uses the alias at d−1, whereas a singleton in that word uses the alias on its own turn. These alternatives use opposite signs at a shared boundary.

In the word starting at 20 only exits through site 4 can reactivate. In the last word exits through 8 can reactivate. For t=19…22 take the smaller of the first-arrival lower and floor(2^(t−4)/m)/2^(t−4). For t≥23 use 8 instead of 4. At least the indicated number of turns are free from the exit. The dyadic lower is nondecreasing in the gap. No two eligible return aliases on the same label are possible from 19 through 26 by the spacing above. At 23 the earlier pool also satisfies the weaker lower for the new arrivals in the next word. The count multiplies by choose(available,a) for a newly used labels. It can use the common lower regardless of which labels were previously used.

After slot 11 sample the three roles from inactive originals. For pool counts nᵢ and selected counts rᵢ summing to three multiply by ∏choose(nᵢ,rᵢ)/choose(14,3). This recovers the fixed-name price by symmetry before the marker tests. An exited role has at least sixteen free turns through its marker, giving at least 0.968/m. For unused roles remove equal owners and all previously tested alias sites through 11. The same rate holds at 28 and 29, checked by integer interval counts. Use the marker, near image and carrier factors of [Handoff §2](ThreeGridHandoff.md), omitting active grade-zero far. The roles cannot send or visit at 27.

## 3. Ending the selected paths

For exits still unavailable at 28 take idle mass at least 0.997. With r≥10 free turns remove the three forbidden terminal differences 0, σ, 2σ at cost at most 3c(2^r)/2^r. At shorter gaps the parent of the final turn is nonzero and too close to be an alias. For exits with 1≤r≤8 also allow active B or C, using the suffix that copies the target. No later flag occurs. The last direct flag fixes the key there and the copy suffix fixes a key at 28. The fresh option pays at least 2^(−r) and the departure option at least 1/512 for r≤3 or 1/1536 otherwise, so retain the latter. Exclude A even where the rule would still permit it.

For available unused labels retain idle 0.978. With different owner exclude both aliases on 7…27, a loss of at most 42/1920. For a recycled label exclude all eligible aliases on 19…26 after its admission as well as the three terminal sites, at most 19/2048. Earlier untested contacts on a recycled label need no exclusion for idle. The actual terminal test still holds.

For active available labels fix the single terminal site at difference 1024 after orientation. Retain 0.93/m. For a recycled exit at u≤12 start with floor(2^(28−u)/m)/2^(28−u). Remove any new alignment or flag after u by excluding sites 0, σ, 2σ, 3σ/2 in relative coordinates at each site date v. From a departure the first new such event needs at least nine steps, and the specified terminal site cannot follow one within eight steps. Hence the subtraction is at most

    Σ_{v=u+9}^{19} 4 c(2^(v−u)) c(2^(28−v)) / 2^(28−u).

For a different owner without prior use, take the unconditional floor less the equal-owner ceiling, and subtract the analogous four-site bound from v=7, using 16·2^v prefixes and dividing throughout by 15·2^28. Both inequalities are checked in the script. The retained key is cold with no recent flag, so the A filter permits it. Its earlier departure, if any, is at least sixteen steps old. For each fixed suffix at 28 the retained mass is at most c(2^r)/2^r times the peak at the departure, by summing over the intervening suffixes. This is at most 1/2048 and thus below even the discounted gone fee. One terminal key suffices within each trace. The recent copied exits have a different last flag date. Centered alternatives share a common terminal site. No incompatible maxima are added.

The counted histories are disjoint per seed by first use and first eligible return. At any fixed rank draw the required direct successes imply W=none. Ignored earlier service cannot alter that choice. No witness predicates split these supports. A refusal at 27 is built into the count. All rank inversions use the exact word multiplier before flooring at mesh 2⁻²⁴⁰. The state updates also round down. For g active labels denied A and n unrestricted active labels, assign a of the latter to A. The color multiplier is (n+g)! choose(n,a)/choose(n+g,a) after summing B and C assignments at their respective entries. D has zero continuation at 28. The scalar includes weight, unit cap, the ordered three roles, the common head fraction and the three marker denominators.
