# Does the replay price dominate the three-grid charge?

**Update.** Section 8 disproves the sufficient coefficientwise prefix test of section 4 on all 15 pilot cells. The weaker comparison after evaluating a fixed continuation remains open.

**Stage 1.** The contraction has a positive counting interpretation. Two comparisons are still needed to conclude that its output bounds the Lean grid. One must price **all grid histories** by the prefix input rows, including discarded mass. One must also show that the transfer prices a **single admissible Menu** for each cell and first shape. An upper bound on the smaller physical event alone proves neither comparison.

Labels below distinguish **proved** (Lean), **paper** (an identity or implication given here), **numerical** (a check on stored inputs), and **open** (a missing inequality). Private replay references refer to branch `bramcohen/shrincs-golf` by filename. All displayed coefficients are to be interpreted over the rationals.

## 1. Choose the quantity that the join can actually bound

Fix i, date j and width index k. Write q=i+4, H=q+1, w=16·2^k, t=j+1, b=4⌈t/4⌉ and lag=b−t. Write (u)ᵣ for the falling factorial. Let Mₛ be a Menu fixed for each first shape s. Define

    G = weight(i,k) (q)₃ Σₛ Σeligible p cost(j,s,k,p) Eᵣ gridSum(s,p,r,Mₛ.table).

**Proved.** [Ledger.priced](../../src/Uniform2754ChainThreeLedger.lean) bounds occurrenceCost by source, using a plain grant on the five cubic dates and the quota route elsewhere. [estimateCell](../../src/Uniform2754ChainThreeFold.lean) and [projectedLe](../../src/Uniform2754ChainThreeLaunch.lean) take the weighted source through totalEstimate to projectedCell. [Book.paid](../../src/Uniform2754ChainThreeBook.lean) bounds projectedPrice by the book price. [priceEq](../../src/Uniform2754ChainThreeProfilePrice.lean) and [compactCharge](../../src/Uniform2754ChainThreeGrid.lean) identify the assembled price with the indicated weighted atom sums after the outer factors are applied. Thus paid ≤ G for an admissible choice, and G is exactly cell M. At byGrid take U equal to the grid expression itself on active cells and zero elsewhere. This discharges the pointwise cap by reflexivity. Equivalently use byMenus.

**Paper.** It suffices to bound G by the retained join price J plus an omission allowance E. The join sums first shapes and assigns labels before returning a cell. It need not bound each individual gridSum or every target prefix by its average. Splitting a pooled output back into shape caps requires a separate argument.

**Route split.** Uniform2754ChainDirectFix.md selects the quarter replay at j=3…24 excluding 19 and 23 (1,500 input cells before inactivity filtering). For j=19,23,25,26,27 use the [five-site cubic replay](../Uniform2754ChainCompactWindowLedgerFiveCubic.md) with e=0 and no extra label. The latter grants the unused word suffix. To pool the Lean e cases there, prove their totals fit the granted prefix while preserving the same continuation. A partition of physical paths alone does not prove this for upper prices. The cubic arithmetic has a **numerical** check on 375 cells. Inactive cells use [threeZero and filteredEq](../../src/Uniform2754ChainThreeInvoice.lean).

## 2. What a rank coefficient counts

**Paper.** For a four-date word let D be the exact set of failed direct tests. Use K prescribed centers, N new ordinary roles, I survivors. Hold the target rank fixed. For a set F of tests to fail, forbid every individual direct hit on F. For one prescribed label let c,d be the total allowed run masses departing and surviving. For one new role use a,b′ in the same order, summing over permitted arrival slots and excluding the prescribed contribution. Each run is weighted by its fair direction probability and the count of **whole** helper ranks satisfying all of its restrictions divided by the radix. Fresh site and label fees come later.

For a given slot restriction, the coefficient of z^I in

    Σtarget,F⊇D Pr(target) (−1)^(|F|−|D|) (c+dz)^K (a+b′z)^N / N!

counts the unordered fresh-role mass with exactly those deficiencies and survivors. Indeed a run tuple failing E contributes the sum of signs over D ⊆ F ⊆ E, equal to [E=D]. One may combine equal linear factors before taking powers. This gives the signed atom weights in [pack_rank.py](../../generators/pack_rank.py) and the multiplication in [pack_rank.cpp](../../generators/pack_rank.cpp). Only N advances divide by the new degree. The survivor polynomial is an ordinary generating polynomial, with exponential normalization on the new roles.

Let W be unrestricted, V forbid fresh activation immediately after any deficiency in slots 0–2 of D. Apply the **same fixed restriction for D throughout the transform**, including supersets F. The two exported populations are W−V and V. They partition positive tuples, including V=W when N=0 or the low three bits vanish. For K=N=0 only the full deficiency mask survives. Nonnegativity follows after inversion. Clipping floating residuals or increasing individual signed summands supplies no certificate. A check on rank generation, even an exact equality, concerns these counts only.

## 3. The Menu and the backward comparison

**Open, with a sufficient local test.** For each s use the [Menu](../../src/Uniform2754ChainThreeCatalog.lean) priced by the corresponding replay. Set its population bound to H if using an H-label wave proof, provide f with Wave.valid H f, and use the replay's depth budget g and its chosen stopping policies. [Policies](../../src/Uniform2754ChainRepairPhysicalAdaptive.lean) index the date and backward demand, then the slot and current assigned count, then the stopping parameters. Decisions must respect those arguments. They cannot depend on the grant atom, hidden prefix or a subsequent choice of cheapest summand. The binary continuation indexed by counts alone is not a Menu.

Construct B_d(P,σ) by grouping the **one-step** rank and marker products by predecessor census and the six shape fields in [CarrierBins](../../src/Uniform2754HighLoadCarrierBins.lean). Use this for Mₛ.table d. For every fixed incoming lane assignment and every family V of available bins of these indices with distinct anonymous strips, require

    Σv∈V rankMass(v) ∏runPart · chargeList(v) ∏usedPart / (perm(v) fresh(v)!) ≤ B_d(P,σ).

**Proved interface.** This is binBoundOpen_iff. The strip condition permits one representative per strip. If multiple representatives have different charges, bound their maximum before summing. For a finite enumeration there is also a canonical least table at fixed policy. For each lane assignment sum the largest binMass per distinct strip in this fiber, then maximize over lane assignments, using zero for an empty sum. Injectivity gives the upper bound. Selecting one maximizer per strip realizes it, since the premise imposes no further joint compatibility. Thus a transfer smaller than this table on a needed fiber cannot serve directly as that Menu. Establish finiteness of the enumerated image or exhibit explicit dominating representatives before using this test.

A sufficient **paper** proof is to allocate disjoint positive run and record terms to the distinct strips, paying each displayed mass. This must reconcile N! for ordinary arrivals with fresh! for the whole operation, including tags, and account for the permutation scale. The rank identity alone only prices the direct run part.

**Open.** Match the outer coefficients to W−V and the refined coefficients to V as in [pack_transfer.cpp](../../generators/pack_transfer.cpp). At a generation-zero outer term requiring the inner quarter, replace that term by its product with the inner payment only after proving the extra condition for the restricted population. The disjoint split prevents charging both versions. Check the quota, silent-bit restoration, grouped return fees, release ages and last-window rate (1/256 at 32, 1/512 earlier) against the same policy. A refinement proved only on actual paths need not bound every available bin.

**Paper induction, open premises.** At date 36 require T₃₆(K,h) ≥ max(table8 K h,0)/h! on terminal censuses, with nonnegative values elsewhere. [rolled](../../src/Uniform2754HighLoadCarrierRolled.lean) fixes this normalization. [pack_rank_terminal.py](../../generators/pack_rank_terminal.py) sums the rank populations by deficiency count, convolves one cone polynomial per missing slot and applies the guard fees with binomial survivor choices over the last two words. Numerical agreement with stored values leaves the comparison to table8 open. For d=32,28,…,b verify coefficientwise

    T_d ≥ Rolling.roll ((binTable H B_d).step d) T_(d+4).

Nonnegative coefficients then give T_b ≥ rolled at the start. Keep Colors.scale when applying this to closing. Dropping degrees above H is valid only when distinct occupied slots cannot exceed H and no later operation can reduce a discarded degree into a retained one. Check this at the indexing operation that discards it.

## 4. Positive prefix and grants

**Proved interface, open comparison.** Expand choicesAt, localRows, feeAt and closing using contractedEq and gridEq. Freeze the target prefix and split by the self-consistent lit vector, owner, record histories, lane choices and rank masks. Use positive terms after the rank inversion. Each label seed set contributes its Idle.debit including its account rate, and closing contributes the scaled continuation. The replay prefix P_K must dominate the resulting masses, with scalar, unitCap, head factors, owner copies and ordered role choices accounted for exactly once.

One sufficient test avoids specifying a pointwise continuation. Treat each T_b(K,A,B,C,D) as an independent nonnegative variable. For each such census collect its coefficient on the expanded grid side and the join side in section 5. Prove the former is at most the latter for retained histories, after summing the allowed first shapes and averaging over r. This gives the desired inequality by a dot product. Equivalently maintain the invariant at every prefix state that all incoming positive history weights assigned to it sum to at most its stored mass. Initialization, each grouped transition and final assignment must preserve that invariant. Local nonemptiness of each label seed set is weaker than exhibiting a joint physical trajectory. The physical cylinder argument in Uniform2754ChainRepairPhysicalPositive.md is for a different load range and by itself gives no such grid invariant.

The comparisons to check at the cut are the following.

* **Stopped carrier.** For generation vector (far,1,near), the three possibilities are (0,1,1), (1,1,0), (1,1,1). The root minimum is max(0,11−log₂ w−t). In positive relative-run coordinates a first departure at step d fixes d target bits, costing 2^−d on average. Following through the near generation fixes that many bits. Once the remaining factors have target-independent bounds, these are the ordinary fair-center weights. The head and the additional near turn cancel their inverse costs. Keep the physical near label's extra spent bit at reuse. Uniform2754ChainRepairPhysicalCarrier.md gives the path argument. Its use for grid fees needs the same uniformity after grouping.
* **Restart.** On the quarter route retain the first further miss e or the no-miss case, granting the rest of the word but retaining survivors. Keep the original target rank shared across the whole word. For e>0 put J₀=8−e and u=512/2^J₀. At positive demand D₀ the extra grant pays min(1,max(0,width−u)/D₀) per allowed point. If the sum of excess widths reaches D₀, these payments sum to at least one. The Lean [quota route](../../src/Uniform2754ChainThreeQuota.lean) handles the occurrence side. For the grid, match the weights of all eligible extras, including the outside-label multiplicity and its return fee, to the four grant coefficients in pair_second_partial_join.py. Never apply the physical covering inequality in reverse.
* **Stops.** For each allowed generation tuple multiply three factors 1+β_B X+β_C Y+β_D Z. With starts lag+4, lag+8, lag+12 the coefficient β is 2 raised to minus min(11,max(latest,start)−spent), where latest is 9 for the first role and 10 for the others, and spent is the generation plus one for the near role only. Summing by multiplicity gives the [stop polynomial](../../scripts/three_stop_coefficients.py). This expansion is **paper**. That the grid account for each assignment is bounded by those rates and has no additional earlier use is **open**.

## 5. Join identity and direction of the inequality

**Paper.** The following is the contraction in pack_join.cpp, before the common cell weight. Let Sᵢⱼₗ be the chosen stop polynomial coefficient for B,C,D reuses. For K centers define the moment

    R(h,y;i,j) = Σ_{A+B+C=h} T_b(K,A,B,C,y) (B)ᵢ (C)ⱼ.

Use zero for impossible indices. Let ε indicate a required extra owner and let x₀,…,x₃ be its no-reuse and B,C,D grant weights, using (1,0,0,0) when absent. For each prefix row (including restart choice) set U=H−K−3−ε. Sum over f,d≥0 with f+d≤U and stop terms (i,j,l), writing h=f+i+j and y=d+l. The summand is

    P_K[f+ε] · (U−f)ᵈ_fall · 2048^(−d) · Sᵢⱼₗ · (y)ₗ ·
      [ x₀ R(h,y;i,j)
        + ε ( x₁ R(h+1,y;i+1,j) + x₂ R(h+1,y;i,j+1)
              + x₃ (y+1) R(h,y+1;i,j) ) ].

Here (U−f)ᵈ_fall means the falling factorial of length d. An ordered assignment of i,j,l distinct marked labels to B,C,D has (B)ᵢ(C)ⱼ(y)ₗ choices. A D extra changes (y)ₗ to (y+1)ₗ₊₁. The remaining d slots draw distinct unused labels at a point price of 1/2048 each. The extra consumes one prefix owner even without reuse. These are exactly the moment indices and factors of the loop. No separate 3! or extra free-label draw is warranted. Check the prefix convention for (q)₃ before multiplying by any further factor. The historical replay applies the width-load weight and 1025/1024 once. Verify its unit conversion against weight and scalar before comparing with tripleCell.

**Paper implication.** If sections 3 and 4 hold, substitute the larger continuation, apply the retained coefficient comparison and add omissions. Every multiplier is nonnegative after inversion. This yields G ≤ J+E. Evaluating this formula on binary input, or rounding its result upward, gives only a **numerical** check until the inputs, pruning decisions and operations have rational enclosures.

## 6. Pruning and the final row

**Open.** Charge each first discarded prefix once. For a grid comparison a threshold on the parent mass alone is insufficient. Bound its *entire omitted grid continuation*, including artificial multiplicities, or give a normalized continuation bound that makes the threshold applicable. A probability bound of one on physical success cannot automatically be used for a sum of fees. If the prefix proof instead controls only the physical event, the separate Invoice interface can use that comparison directly, but it does not establish G ≤ J+E.

**Paper count, proved budget.** With I=54·binom(q+4,4) and F=partialEnds(q), the allowance counts 17I+416F checks. The latter factor is eight artificial strings times 52 partial steps. In F sum over k+r≤q−3 and the full x≤q−k−r range. Do not impose k+x+r≤q−3. Prove that the discarded families fit this count and each normalized omission is ≤10^−48. Then Σⱼ Eᵢⱼₖ ≤ debit(i,k). [Invoice](../../src/Uniform2754ChainThreeInvoice.lean) proves the total debit is at most 1.564343 μG and the triple budget includes 2 μG. Do not add a second pruning reserve.

**Paper conclusion, numerical premise.** Certify Σⱼₖ max(0,J−tripleCell) ≤ reserveTicks(i)/2³² on each row. Since max(0,G−B) ≤ max(0,J−B)+E for E≥0, the debit covers the omitted terms. This is exactly the row premise of byMenus. The first decisive checks are the one-step bin comparison and the prefix coefficient inequality. Neither follows from agreement between rank tables.

## 7. Which prices actually entered the ledger?

**Numerical, exact on the published decimal strings.** Run `python3 -I -B docs/reduction/scripts/three_grid_prices.py DIR` with the private CSV directory as DIR. The private CSV arguments are supplied together by directory. It must contain Uniform2754ChainCompactWindowLedgerFiveCellsD.csv, Uniform2754ChainCompactWindowLedgerThreeGain.csv, Uniform2754ChainDirectFix.csv and Uniform2754ChainWholeThree.csv. The script reads the stored rows without rebuilding tables. It checks the route and charge against Uniform2754ChainWholeThree.csv for all 2,025 triples (q,w,j), unpacks the 48-bit fields of tripleWord and checks the row totals against tripleTicks.

| Route | Keys | Cells | Stored sum, μG (rounded) | Booked ticks of 2⁻³² μG |
|---|---|---:|---:|---:|
| empty | j=1,2 | 150 | 0 | 0 |
| priorDirect | j=19,23,25,26,27 | 375 | 341.797291548 | 1,468,008,189,246 |
| newDirect | remaining j=3…24 | 1,500 | 1,463.454558492 | 6,285,492,506,624 |

For **priorDirect** the source is Uniform2754ChainCompactWindowLedgerFiveCellsD.csv, column direct, equal to use and to the stop column of Uniform2754ChainCompactWindowLedgerThreeGain.csv. With the common prefix Uniform2754ChainCompactWindowLedger, Three.py takes size-three inputs through t=26 from the regular stream and t=27,28 from the additional end stream. It joins at tier q+1 with the stopped coefficients, sums K, and applies the width-load weight. ThreeCompare.py applies 1025/1024 before ThreeGain. No further enlargement applies to the stored decimal.

For this route let Y=B+C and let cᵢⱼₗ be the coefficient of xⁱyʲzˡ in

    (A+4X) [3A²+30XA+64X²+2W(5A+32X)+2Lz(A+6X)],

where A=1+z, X=x+y, W=x at t=26 and X otherwise, and L indicates zero lag. This is the [rescaled cubic](../Uniform2754ChainCompactWindowLedgerFiveCubic.md). Specializing section 5 with ε=0 gives, per term and continuation row, f=a+Y−i−j and d=D−l. For nonnegative f,d with f+d≤H−K−3, the unweighted summand is

    P_K[f] T_b(K,a,B,C,D) cᵢⱼₗ (B)ᵢ (C)ⱼ (D)ₗ (H−K−3−f)ᵈ_fall / 2048^(i+j+D).

For **newDirect** use Uniform2754ChainDirectFix.csv, column quarter. Uniform2754ChainDirectFixInner.py joins the partial and aligned inputs at tier q+1 with the refined transfer, applies the width-load weight and 1025/1024. Uniform2754ChainDirectFixJoin.py selects the 1,500 keys. Use section 5 with all admitted restart indices and the extra grant. Do not add the overlapping plain, partial or mixed columns.

For every priorDirect key the booking in ticks equals ⌈2³²·price⌉. For every newDirect key it equals 4096·⌈2²⁰·price⌉. All inactive prices and bookings vanish. Therefore the positive excess of these **stored** charges is zero in each row before pruning, leaving the full reserve (minimum 11,489 ticks in row zero). This closes the route and rounding audit. It leaves the two replay inequalities and the omission proof above, plus the enclosure of the actual coefficients used in both routes.

## 8. A separating prefix coefficient on both routes

**Paper counterexample.** Treat T₂₈(K,A,B,C,D) as the unscaled continuation variable in closing, so its grid coefficient includes Colors.scale. In every pilot cell put H=q+1 and take

    K = 1+[j=27],   A = H−K−2,   B=C=D=0.

The join coefficient is **zero**. The grid coefficient is **strictly positive**. Consequently a proof for arbitrary nonnegative continuation tables fails even after averaging over heads and pooling first shapes, restart choices and labels. This does not compare the two dot products at the actual rolled table.

### Join support

**Paper.** In section 5, zero B,C,D forces i=j=l=0 in the stop polynomial and excludes each extra reuse. Thus f=A and K+A≤H−3−ε. Our index has K+A=H−2. This argument applies to both the cubic and quarter inputs, independently of the values stored in P or the rank tables.

### A positive grid family

**Proved identities.** [contractedEq](../../src/Uniform2754ChainThreeGrid.lean), [allEq](../../src/Uniform2754ChainThreeContract.lean) and [foldEq](../../src/Uniform2754ChainThreeOpening.lean) undo the signed columns. The resulting terms count accepted rank tuples and multiply nonnegative label fees. Cold labels have all five options A,B,C,D,none. In [assign](../../src/Uniform2754ChainThreeAssign.lean), the near endpoint passes through [Journey.atCut](../../src/Uniform2754ChainThreeCut.lean). Its cold account is ordinary fresh. Thus it can contribute to A even though the stop polynomial has no such monomial.

**Paper construction.** Use s=2 and (e,extra)=(0,none), eligible with fraction one. Set t=j+1 and b=28. Keep target bit j equal to zero and, if t<b, bit t equal to zero. This has head share α=1/2 if t=b and 1/4 otherwise. All target owners are allowed. Work in relative sites, subtracting the target site at the indicated date, modulo 2049.

1. Pick one of the q−3 ordinary labels outside the three roles. Follow the target through b and take the centered lane. The inserted label follows through t and takes the required one at t. It is centered if t=b and otherwise stays cold through b by taking subsequent zero turns. In the latter case give it lane A.
2. At t choose differences 514,513,513 for far, middle, near. Relative to twice the target's site at t the marker sites at t+1 must be 1028,1027,1026. Indeed [markedSite](../../src/Uniform2754ChainThreePins.lean) gives 2+1−(1024+v) modulo 2049 for v=0,1,2 in this reflected frame. Take turns 0,1,0 respectively. On the next edge take 1 for the near label as required. Take all other remaining turns through b zero. All three are cold at b. Give far and middle the idle lane and near lane A. Conditions beyond b restrict the supporting seed suffix even though the trace ends at b.
3. Put each of the q−4 remaining labels in A with relative site 64 at b. No such label supplies a visit, send or child pair at j. Indeed its difference at t equals (64+x−y)/2^(b−t) modulo 2049 for suffix integers x,y below 2^(b−t). The script checks all these differences and the three marker differences against the sibling at 1 and its children 2,3. The selected centered label sends at j without visiting or providing a pair.
4. For the [schedule](../../src/Uniform2754ChainThreeSlots.lean), require the selected label's digits to be at least the target's at all dates below b except j, and strictly less at j. Its sends pass every earlier and restarted test, and the original test at j fails. Other ranks are free. In each of the first six blocks equal digit sum forces equality of the whole word. In block six count ordered rank pairs satisfying these four comparisons. Call the product of the seven rank probabilities Rⱼ. It is positive using the actual multiplicities in [Alias29Alphabet](../../src/Alias29Alphabet.lean).

### Lower bound in the grid normalization

**Paper.** Fix the target and the selected label. Normalize each label's debit by w·2⁴⁶. This follows from scalar by cancelling 64/w owner copies per helper, averaging the 64 target owner codes and cancelling the rank counts including [Leftovers](../../src/Uniform2754ChainRepairPhysicalProductRanks.lean). The rank fraction Rⱼ remains. The idle debit uses actual cardinality. For a nonempty fresh or resized centered set the normalized active debit is peak/(w·2ᵇ), by [Tight](../../src/Uniform2754ChainThreeTight.lean), [Idle.debit](../../src/Uniform2754CompleteIdleBins.lean) and [Density.debit](../../src/Uniform2754CompleteDebit.lean).

Put N=w·2ᵇ, m=⌊w·2ᵗ/2049⌋. Every specified site at t has at least m prefixes by reducing the unrolled interval. For each label the retained seeds all have one fixed site at b. Fix a common admissible suffix per label for active lanes. Partitioning these seeds by trace, the sum of the fiber maxima is at least the size of that fixed [key](../../src/Uniform2754CompleteDensity.lean) across the traces. This counts distinct seeds even if several have the same trace. For idle lanes allow every suffix after the last imposed bit. Hence the following lower bounds multiply.

| Label | Normalized contribution |
|---|---:|
| Selected and inserted, each | 1/N |
| Far and middle, each | m/(w·2^max(b,t+1)) |
| Near | m/N |
| Each other ordinary label | ⌊N/2049⌋/N |

The selected label is distinguished by its hot flag among the ordinary nonroles, so the q−3 choices are disjoint. Multiply the product by weight·unitCap·(q)₃·(q−3)·α·Rⱼ·A!·(w·2^(t+1)·2). The factorial comes from Colors.scale and the last factor is the grant cost.

**Exact arithmetic check.** Run `python3 -I -B docs/reduction/scripts/three_grid_separator.py --exact` for the rational lower bounds on grid coefficient minus join coefficient. The script uses the alphabet directly because the comparison precedes the continuation. Without the flag it prints log₂ of each positive lower bound, rounded for display. These are coefficients per unit of T₂₈, not excess charges over the booking.

| Row | (25,0) | (25,1) | (24,1) | (24,2) | (27,2) |
|---|---:|---:|---:|---:|---:|
|0|4.683|1.425|−2.577|−8.711|1.282|
|12|−80.966|−82.564|−86.566|−92.532|−85.347|
|24|−171.287|−171.224|−175.226|−181.025|−174.732|

**Open.** A fixed-table argument could use relations among different continuation entries. Alternatively a different book could retain label-specific restrictions on early use. Neither follows from the independent-coefficient test.

## 9. Size after charging the continuation

**The coefficient alone has different units from tripleCell.** Write L for the lower bound in section 8 and B for tripleCell. The witness would suffice to prove an overrun at a fixed table T if T₂₈(K,A,0,0,0) > B/L. This test has no dependence on any other census entry. There is no such lower bound just from nonnegativity.

**Paper, for the replay polynomial.** One explicit nonnegative part of the continuation can be evaluated without the complete transfer. Retain only ordinary words with no holes, no marker assignments or reuse, and K centers all following through 44. At date 28 take the free sibling-visit alternative for each fresh role in any of the four slots, yielding 4·(1/2)=2 per role before the factorial. No such role survives. In later words take no fresh roles. Let Dᵣ(K) be the probability that K independent helper ranks collectively dominate each digit of the target in word law r, and G(K) the exact guard probability with K aligned helpers. The restricted value is

    T₀ = (2^A/A!) · 16^(−4K) · D_middle(K) · D_last(K)^3 · G(K).

For D use inclusion-exclusion on the four digits, powering the one-helper avoidance probability to K. For G use only the aligned column in the guard polynomial and its Kth power. The unrefined and refined rank populations agree here since the deficiency mask is empty. The term uses the constant branch of the marker product and zero reassignments in both transfers. Thus L·T₀ is a lower bound for this grid family **evaluated on the positive replay continuation**. A lower bound on arbitrary Lean Menus would additionally require showing they include this branch. An upper comparison from Lean to replay cannot be reversed.

**Exact arithmetic check.** The separator script prints L, B/L, T₀ and L·T₀/B in log₂ units, or as fractions with `--exact`. The following entries are log₂(L·T₀/B). The largest ratio is about 2^−13.884. This partial continuation does not establish any overrun. It also cannot certify that the full table fits.

| Row | (25,0) | (25,1) | (24,1) | (24,2) | (27,2) |
|---|---:|---:|---:|---:|---:|
|0|−32.889|−31.882|−39.796|−45.931|−13.884|
|12|−164.080|−162.863|−165.868|−164.887|−144.243|
|24|−290.809|−289.581|−293.605|−292.610|−270.620|

For row zero the log₂ thresholds B/L in that order are −24.331, −25.338, −17.423, −11.289, −32.282. In particular the positive log₂ coefficient at (25,0) is **not** a 4.683-bit booking excess.

## 10. Physical contact versus the opening sum

**Proved interface.** [Lane.honest](../../src/Uniform2754ChainRepairPhysicalPoolView.lean) requires A to imply [near](../../src/Uniform2754ChainRepairPhysicalNear.lean). This means an actual Used step during the word or a current Visit with now. [restore](../../src/Uniform2754ChainRepairPhysicalBackward.lean) gives this implication for physical backward lanes. In contrast, Opening.options checks only centrality. A positive Idle.debit is a price and does not establish contact.

**Paper, j=24,25.** In this witness the near marker at t+1 has relative site 1026 since turn t is zero. Its forced outward bit gives difference 3 or 4 at t+2. At 28 the difference is therefore in 3…9. Through the next four steps neither child nor send can meet the target's child pair. A now visit at slot u with positive grade g has u+g+2≤4 and actual generation g or g+1. Grade zero uses generation zero. All those candidate sites are excluded by doubling the difference interval and testing the oriented marker positions. The script checks the entire range of future turns. Thus **the physical contribution to this A assignment is zero** at these dates. In particular it is not necessary to pay this witness in a tighter physical opening.

**Paper, j=27.** Here site 28 precedes the forced outward edge. A genuine near contact can occur. With target site zero at 28, take target turns 1,0 at 28,29. The three marker sites at 29 are 1028,1027,1026. Their pairs at 30 cover 4,5,6,7, so the failed sibling at 27 is Joined. The near label takes 1 at 29, visits 4 and sends to 3, precisely the target sibling. Its site before that send differs from the target's 1. This is Used. A following center can fail rank at 29 and pass the other three tests in that word, with the near rank supplying the missing digit. Subsequent centered matches and an equal terminal word suffice. Far and middle need no suffix appointment. This establishes possible local use, without asserting that every label assignment in the expanded grid is physically necessary. In particular a common-child substitution that has already carried this contact must avoid paying it twice. One cannot infer a universal ban on near A from the marker name.

**A separate spurious term at every date.** In the same prefix exchange the A and idle choices of near and far. The coefficient stays positive because the far account has positive grade-one returned tariff and the near seed count is positive. Far and middle are actual grade-one Visits in block 24. The theorem absentVisit rules out near at 28 for either. This second lane assignment has zero physical mass even at 27.

**Paper interface repair.** Reject A only with a proof that every supported seed for that label lacks near contact, including all permitted shifts. In [afterDraw](../../src/Uniform2754ChainRepairPhysicalAdmission.lean) retain the honesty conclusion currently discarded by `obtain ⟨ok,_⟩ := restore …`. Transport it through the starting-lane projection. Thread the resulting restriction through the admitted tags. In [evaluateIdle](../../src/Uniform2754CompleteIdleBins.lean) the fiber argument only uses membership of taggedStart for tags actually in V. Replace the full startSet premise by this membership and use the filtered set in idleRolling, idleRate and the quotient bound. Only then filter Opening.options in the book. Dropping terms solely in the final arithmetic would leave the existing price theorem unusable. A separate common-child argument or fixed-continuation comparison remains necessary for the real case.
