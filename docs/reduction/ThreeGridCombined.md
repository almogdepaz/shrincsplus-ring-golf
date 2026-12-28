# Two ordinary departures exceed the target after marked resizing

**Paper obstruction at positive replay.** Even after [marked resizing](ThreeGridResize.md), retaining the original ordinary accounts and lanes costs at least **3,729.70 μG** at j=27, k=0 alone, summed over rows 1–24. This already exceeds the entire three-item target of 1,870.230649 μG. This test needs no marker reactivation, no return factors and no missing-slot repair. It concerns the certification price. It gives no lower bound on physical occurrence.

Run `python3 -I -B docs/reduction/scripts/three_grid_combined.py`. The four columns after i are separate comparisons, in μG. They are **not additive**.

| Retained calculation | Sum |
|---|---:|
| k=0, at most one additional active label, no returns | 3,729.703517 |
| All widths, up to three additional active labels, direct returns | 10,320.096010 |
| Same, allowing A only for the additional labels | 2,235.569537 |
| Same as the second, changing both ordinary departure credits to gone | 2.092226 |

The last column reprices only the displayed witness. It is not an upper bound on the new grid. The third column tests removing A from the two selected ordinary labels and the near endpoint, with the original other choices still present.

## 1. Prefix

Use the [direct construction](ThreeGridDirect.md) at j=27. Let q=i+4, w=16·2ᵏ and N=w·2²⁸. Use all three shapes with restart zero, no extra and all target heads. Reflect locally as in the direct calculation. The grant costs sum to 10N. The inserted label is centered and contributes 1/N. Keep far and middle idle and near in one of A,B,C. For each of these three markers retain the uniform lower factor floor(N/2049)/N. This uses all marker prefixes for each idle role and one fixed preimage and suffix for the near role. The idle fees are insensitive to marked resizing.

Choose an unordered pair from the q−3 ordinary labels. They use the target owner, follow the target to departure dates d and 26 respectively, visit the sibling then copy the target turns through 27. Take 18≤d≤26. There are two assignments of the dates if d<26, one if equal. Both are cold and active with fee at least 1/N per label. The final differences are ±2^(27−d) and ±2. These avoid 0,1,1025,1026 in the oriented frame. They neither send nor visit at 27 and give no child coverage. The marker preimages still miss by the direct calculation.

Before d either of the two ranks may serve each digit. Date d passes by the visit. Require the second label alone on d+1 through 25. Date 26 passes freely. For d=26 require the two alternatives throughout 0 through 25. Let R(d) be the probability of these sufficient conditions using the actual joint word laws. Other labels' ranks are unconstrained. Write

    R = R(26) + 2 Σ_{d=18}^{25} R(d).

Among the i−1 remaining ordinary labels choose a additional active ones. For each active label use relative site 64 at the cut, removing prefixes with the target owner and eighteen matching turns. At most one such prefix is removed since 2¹⁰<2049. Each therefore contributes at least F=(floor(N/2049)−1)/N. An idle label may have any site outside the four exceptional residues above, giving at least U=1−4 ceil(N/2049)/N.

**Disjointness.** Lane vectors distinguish active from idle. Among active ordinary labels, the two selected ones are exactly those whose trace starts with eighteen sends. The first send forces equal owners and turns because the allowed owner differences have absolute value at most 63. Each subsequent send from the common site forces the matching turn. The first visit identifies the departure date. Thus no tuple of traces and lanes is used twice. This is why the exclusion in F matters. At a fixed trace the lower count uses prefixes sharing one key at the cut. Neither sums of competing key maxima nor disjointness of hidden seed histories are being assumed.

For n=3+a active cold labels (near, the pair and a further labels), the common multiplier before color assignments is

    weight(i,k) unitCap(k) (q)₃ choose(q−3,2) 10N R
      · N⁻³ · (floor(N/2049)/N)³ · choose(i−1,a) Fᵃ U^(i−1−a).

## 2. Pricing all these labels

For A+B+C=n, D=0 the number of assignments times Colors.scale is exactly n!. Therefore multiply by n! times the sum of the corresponding T₂₈(1,A,B,C,0) terms. If A is permitted only on the a additional labels, multiply each summand by choose(a,A)/choose(n,A).

**Minimal test.** Use d as above, k=0 and a≤1. With [direct word coefficients and terminal V₂](ThreeGridDirect.md), retain just

    Σ_{u,v} D_middle(1,A,u) D_last(u,B,v) V₂(v,C).

In [pack_transfer](../../generators/pack_transfer.cpp), the empty mask has the single constant monomial. With no returns, the incoming (1,A,B,C,0) uses the next (u,B,C,0,0) and then the terminal with v centers and C fresh labels. All factorials for this transition equal one before the external color factor. Every term has degree at most q+1. This establishes the first column.

**Extended test.** For r of 1+A−u departures and s of u+B−v departures, replace C in V₂ by C+r+s and insert

    choose(1+A−u,r) choose(u+B−v,s) (C+r+s)! / (C! 512ʳ 256ˢ).

This follows by combining the two transfers' assignment factors (C+r)!/C! and (C+r+s)!/(C+r)!. Sum over both return counts. The script checks the C=0 formula against the earlier delayed implementation.

## 3. Repair suggested by the witness

For a selected trace leaving at d the send prefix and first visit fix the entire prefix through d+1. The common site is the sibling. The peak at d+1 is one. Use the [gone construction](ThreeGridMarked.md) at d+1. In A,B,C its normalized fee is at most 1/(512·w·2^(d+1)), a ratio at most 2^(27−d)/512 against the retained factor 1/N. Apply this to both departing labels in the extended calculation, changing no other factor. That produces the final comparison. The physical prefix is still counted. An implementation must install valid accounts on whole trace supports before using reduced fees.
