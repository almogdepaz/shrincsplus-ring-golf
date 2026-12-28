# Prefix projection and retry charges at 2,752

These lemmas use the local execution premises of
[Local rows §§1–4](Uniform2754WorkerThreeLocalRows.md) for the
[revised signer](FSOwnerRedesign2752.md). The arithmetic check
is `python3 -I -B docs/reduction/scripts/fs_owner_prefix.py`.
They do not assume that the old shortage estimate holds for
the full enlarged search.

## Loss under projection

Give every potentially retained output its own independent word,
indexed by site, degree and output ordinal, even beyond an early
stop. Keep all eight degrees of every quarter and half. Put draw
words on a separate table. The new product space splits bijectively
as the old list coordinates times the added coordinates times the
draw table. The projection retains the first old capacity at each
site. Every old assignment has exactly the same number of lifts,
namely the alphabet size raised to the number of forgotten cells.
In particular do not condition the old lists on enlarged success.

Define E by testing the old shortage inequalities on these projected
coordinates, with no repetition tests. Each test has its original
probability, even when unused. Taking the union bound, the owner
estimates in [Shortage](../../src/Uniform2754Shortage.lean) give
39, 17, 27 units of 1023/2^46 respectively. For HT0 the corresponding
bound is 2^−33 including the old residue correction. Define R by
testing all within-list pairs in the enlarged arrays. Each equality
implies equality on 119 independent low bits. No independence between
E and R is required. The complete pair counts, including the factor
eight on menu degrees, are

| Width | Old | Enlarged |
|---|---:|---:|
| 16 | 112897970 | 173341810 |
| 32 | 111270690 | 171714530 |
| 64 | 111633538 | 172077378 |
| HT0 | 134653466 | 162392136 |

Thus even with enlarged repeats, Pr(E ∪ R) is below 39/2^36
for owners and below 2^−33 + 2^−86 for HT0. This fits L in
the proposal. The product law transfers to physical executions by
stopping at the first defect or new packet. Before a defect,
distinct children within each list make distinct ordered pairs into
distinct packets. Different sites, nonces and degrees have different
headers or indices. Each next unexposed packet is uniform conditional
on the exact previous transcript. As in Local rows §3, induction
on exposed cells gives the same stopped-prefix probabilities.
Unused cells may be filled independently in the product experiment.

Off E ∪ R the old requested outputs occur first. Induct from tips
to root. The alternating square enumerates both strips at index j
before increasing j. Hence the entire old square precedes the added
pairs. The old target is met within it, and the saved partner cursor
resumes after the last inspected pair. A child never receives more
than its old quota through this match. That argument covers the
old target at every node, even when a larger target fails later.

Let G be failure of any enlarged count test at a changed join.
Unchanged lower tests are already covered by E. The certificate sum
in [Longer searches](FSOwnerRedesign2752.md) bounds Pr(G) by 1/8192.
Conditional on the list cells off E ∪ R, at least O distinct draw
cells are available, and N off G. They are independent of G because
their indices are chosen entirely from the lists. The probability
of no issue among their strict draws is at most

    (1−h)^N + Pr(G)(1−h)^O.

Pay the event of fourteen initial hit refusals separately once,
including early status 4. Thus L + (1−h)^N + B/8192 + q^14
suffices. This separation is essential. Pr(G) by itself need not
fit the old allowance.

## Pair mass and exact exclusions

For fixed c,d, [rawMass](../../src/Alias29Masks.lean) gives

    mass(c,d) = Σ_a Σ_b multiplicity(b,d) = 512 R(d)
    R(d) = 960·745 + 32·820 = 741440                 for d < 312
         = 960·820 + 32·828 = 813696                 otherwise.

Summing over c gives 512² R(d). The full denominator is
512²·312698880. By the same selected law as
[CallsCensus.last_le](../../src/Uniform2754CallsCensus.lean)
the pair probability is exactly 1/512 of the last-coordinate
probability, at most acceptance · 6/(2160·512), for every mark.
The maximum conditional pair mass is 163/32071680.

HT2 failure writes one to 0x58000+d. HT1 failure ORs bit c mod 8
at 0x59000+64d+floor(c/8). Division with remainder recovers d and
c uniquely from byte and bit. The 210944 locations are distinct.
These are the predicates of [Bitmap.inv](../../src/SignHistoryBitmap.lean)
and [Bitmap.update](../../src/SignHistoryBitmapUpdate.lean).
The unused gap contains all 27 aligned log words. A log write
preserves each tested byte by disjointness. Use byte equality here
even if a larger frame includes the gap. The even log keys encode
(b,c,d), the odd keys (a,b,c,d). Thus every exclusion fixes d and
a union over j failures costs at most j·acceptance/360. This needs
no assumption that the failed addresses are different.

## Completion and cost

On repeated visits to the same upper address the higher suffix
is fixed. Induct down from HT3. The higher selected path fixes
the incoming carry. The tree number fixes all chain and join
arguments. The lower leaf number selects only which marks to
copy. Given the same table, fresh initialized cursors, veto flag,
offer and refusal counters, each comparison and callback therefore
agrees, including second-pass reuse and the status-4 exit.
This is the reached-call argument of [Failure scope §2](Uniform2754WorkerThreeFailureScope.md).
A prior completed failure would exclude the address. Hence a
reached repeat previously succeeded and a completed repeat succeeds.
An external truncation gives only a prefix, never a new retry.

In [attached](../../generators/sign_image_2752.py), the next tree
launch follows a successful return. A zero branches before path
and reveal. Both routines only copy or transform retained data.
There is no sibling rebuild. The root counter is tested and
decremented before each callback, with no replenishment on batch
entry. A callback uses one draw. In [the tree](../../generators/ht3_image_2752.py)
the first list has at most its capacity of appends. Completion
continues the tip list and a second internal list has at most
its capacity of positions including reused entries. Thus charge
twice each internal slot and once per tip call, including two
calls per HT1 or HT2 tip entry. Veto, budget exhaustion and local
status 4 return without an extra draw.

| Phase | Setup | Lists | Offers | Sum | Charged cap |
|---|---:|---:|---:|---:|---:|
| HT2 | 570411 | 202128 | 1328199 | 2100738 | 2100739 |
| HT1 | 917683 | 203040 | 1090041 | 2210764 | 2210765 |
| HT0 | 570411 | 192352 | 1100000 | 1862763 | 1870411 |

At owner failure the same counter argument applies. The owner
lists use C+J in Longer searches, with each tip's cached menu
charged once and internal slots twice. The fixed construction and
97 allowance there cover the pre-search work and replay. No
successful output processing is needed on a miss. For all six
callbacks this uses the proposed branch to miss. The installed
branch returning 4 would invalidate this recurrence. The
[finite replay](FSOwnerReplay2752.md) exercises those exits.
The image-specific frame, cache and instruction refinements remain
obligations.
