# Extending the First charge to dates 26 through 35

Paper proof and exact checks for the middle row of
[Large](Uniform2754WorkerThreeLarge.md) at 2,752 bytes. The required
premise of [large_note](../../src/Uniform2752LargeCut.lean) is

```lean
hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
  2^20 * 10^6 * weightW k (i+1) *
    ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
  else 0) ≤ 9286386
```

Use exactly A of [the early row](DeepFirstInterval.md#1-hypothesis-and-the-event-shared-with-hm)
at q=i+1. Namely the center caps are 33 at zero, 18 at four
and 12 at the ten later boundaries. The arrival cap is 14 in
each block including any compulsory arrival. Only loads 29…45
at each of the three widths contribute. For each pair it suffices
to prove

    (∑ j ∈ Ico 26 36, prob q (fun a r => deepAt j k q a r ∧ A k q a r)) ≤ M k q

where M is the upper forward endpoint in §4 before the physical
weight. There is no spill in M. The early premise already pays
the probability of the entire complement of A, irrespective of
the first date.

## 1. Depth nine and the terminal boundary

Fix j in this interval and B=2048. The first sibling is at j+1.
Use the orientation and marker intervals of [First §2](Uniform2754WorkerThreeEarlyFirst.md).
Depth nine occurs at s=j+10 ≤ 45. In particular
[firstCone](../../src/Alias29ContactsDeepSplit.lean) applies since
9 ≤ 45−j. Write G for the depth-nine indices outside the large
interval union and X for those in G covered by the small intervals,
before omitting endpoints. Every index of G outside X gives an
open site at s. It is joined with remaining height 46−s.

For h=2,…,6 put r=min(h,46−s). Follow all words of length r.
If no send intervenes, the endpoint is joined. Otherwise, at
step l, at most q sent positions have at most 2^(r−l) final
images apiece. Thus the number of distinct images of the open
sites at s+r is at most K_(s+r) + q(2^r−1), with K the known-site
cap from [Sites §2](Uniform2754WorkerThreeEarlySites.md).
This is a union bound, allowing overlap. When s+r=46 use K₄₆=q
because a terminal joined site must be visited.

The map on sets of residues taking both children multiplies
cardinality by at most two. Apply it h−r times to the last
image set without reading any more turns or asserting any more
joins. The indices in X can add at most 2^h |X| images. Translation
and reflection preserve cardinality. Consequently

    M_h(G) ≤ 2^h |X| + 2^(h−r) (K_(s+r) + q(2^r−1)).

The second term is below the cap C_h(q) of First for all 850
triples (q,j,h), with minimum slack 14. Hence every required
small-list lower bound used in the early proof remains valid.
For h=2 the unrestricted depth-nine image has length 2048, so
the simpler count using |G| also applies. This argument covers
an incomplete first sibling. Requiring a complete depth-eleven
cover here would omit draws.

## 2. Edges to the terminal guard

The last first marker is at j+9 ≤ 44. Thus its site is read
before testing any bits of the terminal column. The largest near
age is five, so the near split uses at most six target turns
after j, all ordinary. All first-marker dates have owner support.
The ordinary separation and release bounds are unchanged. There
are two possible new contributions to a noncenter guard head.

### Compulsory exit

Let n=44−j. A non-arriving compulsory contact of near age z
releases at j+z+2 at displacement one. After l further turns
the displacement has magnitude at most 2^(l+1)−1 before reduction.
The first possible useful noncenter guard offset has magnitude
512. Only l=9 and 10 matter because later positions have basic
price 1/B. At lag ten the unit excess is already included for
n=z+12. Add three for n=z+11. Taking the union over z=0,1 on
triples and z=0,…,5 otherwise gives n=11,12 and n=11,…,16,
respectively. If the compulsory contact arrives it uses the run
law instead. No second compulsory release is then needed.

### Earlier first-marker donors

An age-i marker at 1024+x has descendants at lag l=n−1−i>0
in the interval

    (2x−1)2^(l−1) + [0,2^l) modulo 2049.

This follows by doubling 1024 once to −1. Relative to the first
sibling the guard target is in [2^(n−1),2^n). Noncenter witnesses
have offsets J={±512,±513,±1024}. Indeed a common two-turn child
requires 4 times the offset to equal a difference of two integers
in [0,3] modulo 2049. For n ≥ 11 the old donor calculation already
allows every residue, including all these destinations. It remains
to consider n=9 and n=10.

At n=9 the target is in [256,511]. For i≤7 and x≥1 the displayed
unreduced interval lies in [1,383]. Its displacements from the
target lie in [−510,127], disjoint from J. At i=8 only x=1…255
are retained, since both small endpoints were omitted. These
same-date positions have displacement 514…1023, avoiding both J
and zero. No zero-lag edge is required. The only candidates are
x=0 at ages through five, since the other small endpoints were
also omitted. Their first intervals nest, so minimality permits
at most one. On triples i≤1 and the largest excess is 15.
Otherwise the maximum discounted excess is

    max_(0≤i≤5) (2^(i+3)−1) min(1,13/(2^(i+2)−1)) = 403/15.

At n=10 allow every destination. For the direct list the reachable
intervals are exactly the first depth-nine intervals before
clipping. Outside [0,512) only endpoints can contribute, at most
one at either end. Inside, three intervals meeting the same cell
would leave the middle one without a private cell. The age-two
intervals are disjoint, and direct sites at higher ages are
endpoints nested in the corresponding edge intervals. Thus at
most one donor at a cell has age ≥ 2. The age-zero and age-one
excesses are 3 and 7. The age-two excess is 15 and all later
direct excesses after the endpoint discounts are at most 15.
Thus the bounds are 10 on triples and 22 otherwise.

At a fixed interior age i=3,…,8, consecutive x give disjoint
intervals, and their total span fits inside 2049. The undiscounted
maximum per age is 2^(i+2)−1. Dividing by the interior factor
2^(i+1)−1 gives a maximum ratio 31/15. This is sufficient in
the erasure argument of First Lemma 2 for ages three through five.
For a prescribed small-list entry the bound is

    Σ_(i=6)^8 2^(9−i) (2^(i+1)−1) · 31/15 ≤ 3·1024 · 31/15.

Hence the additional interior allowance is 26·31/15 for the
nontriple branch only. The same one-edge restriction as in the
early proof justifies the endpoint discounts before summing over
assignments. Arbitrarily many distinct heads are covered by
expanding the product of the direct and interior sums.

The guard increments to the original dated numerators are therefore

| n | Triples | Other |
|---|---:|---:|
| 9 | 15 | 27 |
| 10 | 10−7 = 3 | ⌈22+26·31/15−13⌉ = 63 |
| 11…12 | 3 | 3 |
| 13…16 | 0 | 3 |
| 17…18 | 0 | 0 |

The subtractions at ten remove allowances already present. These
increments are integer upper bounds applied to both guard flags.
They do not change the acquisition price of an ordinary site at
44. In particular pricing a first site at 44 uses no guard bit.

## 3. From the cover to the retained price

Apply the positive charge of [the early row §§2–4](DeepFirstInterval.md)
with the original depth-nine requirements justified in §1. For
each width the first supported date (7, 6 or 5) is before j+1,
so the number of initial unsupported first-marker positions is
zero. Both branches are available on all ten dates. The private
cell condition, the endpoint omissions and the splitting weights
depend only on relative positions. The free slot or compulsory
arrival is at most j+6 ≤ 41, and even its exit at j+7 is at most
42. Thus the split always acts on the original ordinary route,
with the same one modification and the same exit brackets.

For a later unresolved slot t with j<t≤35 use the actual dated
site list of [Sites §2](Uniform2754WorkerThreeEarlySites.md).
For slots 36 through 43 use the complete suffix test. In particular
at j=35 there are no later roots through 35. Earlier roots are
still included, and the unresolved mask in the block containing
j must still contain j. The three stored activity bits record
only the later roots through 35. Setting them from the actual
mask preserves the inclusion of every permitted source of a
later edge, including the case of an unresolved free slot.

Order all prescribed heads by date as in the early proof. For
ordinary heads the incoming edge bound of that proof applies
unchanged. For guard heads use §2 for the two newly relevant
sources. The same product bound follows by expanding according
to incoming sources and dropping remaining exclusions after the
one-edge discounts. The date-45 tests obey the separation in
[Sites §3](Uniform2754WorkerThreeEarlySites.md), so the guard
continuation still uses the common column law at the recorded
center count. No conditioning on a successful first cover is
needed. This gives the same positive schedule upper bound on
each retained event, with the two guard numerators increased as
above.

## 4. Numerical comparison

Run from the repository root with assertions enabled.

```sh
python3 -I -B docs/reduction/scripts/deep_middle_guard.py
python3 -I -B docs/reduction/scripts/deep_first_interval.py middle
```

The [geometry check](scripts/deep_middle_guard.py) generates
reachable sets by successive turns and obtains the guard offsets
by common-child intersection. At n=10 it checks every distinct
incidence mask against 479 marker families obtained by testing
private cells, including the three triples. It compares both
sets of additions with the dated driver and checks all 850
terminal inequalities using the shared K table.

The [interval check](scripts/deep_first_interval.py) uses the
positive forward recurrence of [the early row §5](DeepFirstInterval.md).
It shares the word operators, dated inputs and guard column counts
with the early checks. For each width and load add the endpoints
over both branches, eight exit brackets and ten dates. The sum
of upper endpoints is M. Since every operation after forming the
word operators has nonnegative coefficients, componentwise upper
rounding preserves the upper bound even across blocks containing
the modification. Multiply by the physical tick weight and take
the ceiling once per pair. This covers 3·17·2·8·10 = 8,160 cases.

| Width | Loads | Tick ceilings summed |
|---|---:|---:|
| 16 | 17 | 5,551,413 |
| 32 | 17 | 3,702,880 |
| 64 | 17 | 32,093 |

For each tick interval [l,h] and t=⌈h⌉, both l−(t−1) and t−h
are at least 0.009930 tick, with h−l at most 10^−12 tick. These
are intervals for the enhanced price. Only the upper endpoint
bounds the event from above. All 51 ceilings agree individually
with the backward calculation in Large. Their sum gives the
required 9,286,386 ticks. The interpretation of the finite
calculations as a charge on the Lean event is a paper proof.
