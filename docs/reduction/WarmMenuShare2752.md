# Reusing the radius-two direct menu passes

For the direct loads 12–28 compute one bank per load and read
the masks and counts from it. The [counting script](scripts/warm_menu_share_2752.py)
finds **314 passes and 98987 nonterminal states** after
sharing. The count covers the single-slot evaluations. It
excludes composition, maximum, rounding, transfer into the lane
words and any repeated reductions between proof batches.

| Quantity | Front including early | Rear |
|---|---:|---:|
| Distinct positive roots before sharing | 4131 | 693 |
| States with each root evaluated independently | 742620 | 108598 |
| Passes sharing residuals | 363 | 231 |
| States sharing residuals | 130864 | 61800 |
| Passes also sharing identical pads after applying the maxima | 203 | 111 |
| States after both reductions | 71092 | 27895 |
| Immediate terms after both reductions | 383307 | 120781 |

## Roots

Use the definitions of AnyGenerated, MenuFirst and MenuStack
at 1ecf9bd5 with prefix Uniform2754ChainWarmProofTraceLagHorner.
At a fixed load and pad, apply a single front slot to one for
each owner d and near or far choice. As k varies, the residual
decreases by k·(2^(d+1)−2). For a positive residual r and the
largest positive root C read offset (C−r)/2 from the same
completed list with residuals C,C−2,… down to one or two.
For action one read residual r−v at offset v/2−1 of the
tail after r. For action two read r−mv at absolute offset
(C−r+mv)/2 in the previous level. All levels are even.
The recursion below r has no dependence on C. Use one for
nonpositive residuals. Do the three possible early slots once
each at their fixed roots.

For the rear, compute one fresh slot for each of the four dates
and one ordinary slot for each of the first three dates. The
last date always has an empty suffix when used. Include the
extra isolated roots for slots 10 and 11 at limits 0 through 5,
10 and 11 in the fresh pass. Their losses and count multipliers
are even, and the window term is independent of the count.
Hence the minimum over every prefix has the same parity as
the unrestricted minimum. The script checks parity and both
child index formulas at all visited states.

Use D=12 for the low flag and D=q for the high flag when q>12.
Within q, compare the two ordinary maxima at every level for
the two pads. If they agree, use only the high pass and trim
the low output after extracting digits. The fresh constant
rule is identical for the two flags. For example the near
and early slots always agree, and the far slots agree through
load 24. The check compares both maxima including the marked
field, with no equality assumption on rounded values.

Also compare the ordinary pad with the constant-term pad 12.
When the two signatures agree, reuse the fresh pass for the
ordinary pass at its unrestricted root. This eliminates 51
further rear passes, already reflected in the final counts.
In particular slot 8 always qualifies. The script also prints
a bit-volume proxy, counting a full rectangular extent per
immediate term. It does not measure time or peak storage.

## Composition

Form the seven nonempty early subsets with four products
beyond the three singletons. Combine near and far before
multiplying by an early suffix. The anchor is constant and
the early and first pushes have no fresh discount. An owner
zero front needs at most seven nontrivial suffix products
independent of k. Owners one and two together need at most
four per k. The last owner has no suffix. This gives at most
3167 products at the 33 load and flag choices.

Construct rear masks in increasing cardinality. For a mask
of size at least two let i be the earliest selected date,
T the already computed suffix, z its constant term, F the
fresh single-slot polynomial and A the ordinary one. Use

    z F + (T−z) A.

This is the suffix action split at degree zero. It needs one
polynomial multiplication per such mask, at most 363 across
the bank. Take the isolated singleton roots separately.

For the rear product put h fastest, s next and n outermost,
all of extent D+1. A retained product has n₁+n₂≤D. Since
s,h≤n, neither inner index can overflow. Any discarded degree
starts above the retained interval even before carrying.
Use the [uniform digit bound](WarmMenuBound2752.md) for the
retained coefficients by identifying the product with the
corresponding suffix action. Keep the same radix for both
factors. An implementation that computed only channels 0 to
s₀ of a factor can fill larger channels with zero for outputs
through s₀, but must still reserve the full s stride or prove
a separate no-alias bound. In front omit the s dimension.
For the selected component the packed composition at D=19
can be checked on the two sets of 210 entries. Run
`python3 -I -B docs/reduction/scripts/warm_menu_share_2752.py --selected`
for this extra check against the dictionary rear evaluation.
