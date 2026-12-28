# Interfaces for the exact high-load proof at 2,752

Use [WarmTrim2752](WarmTrim2752.md) for the order of evaluation
and [WarmPlan2752](WarmPlan2752.md) for the final receipt. These
are proposed interfaces. Only the individual measurements and
proofs identified below have been checked. In particular a
remainder check is a timing test.

## Common data

Use natural numbers throughout the evaluator, including the
indices. A coefficient family is a function of n, s, h in
that order, extended by zero outside 0≤s,h≤n. Here n is the
number of pushes, s the number of marked increments and h
the second inner index. The unit is concentrated at (0,0,0).
In front only s=0 is live. Write D for the pass degree and d
for a local allowance, with d≤D≤28. The four flipped coordinate
choices are independent of the fee fields.

A level has six natural fields v,a,b,c,e,policy. Field e is
the fourth fee field called d in the pilot. The policy bit
pair at 2(r−1) specifies a stop, single or repeated action at
residual r=1,…,512. The list is in strictly decreasing v order.
Use the fee list and shape as parameters of proofs so arithmetic
lemmas do not import the menu tables. Keep computational
definitions independent of Mathlib when possible. Share their
names and prove the specification in a separate import.

## Independent starts

### WarmDigits2752

Use digit(w,b,i) = (w >>> (b·i)) % 2^b and
cut(w,b,k) = w % 2^(bk). Export the following statements.

* For i<k, digit(cut(w,b,k),b,i) = digit(w,b,i).
  Right shifting by b·j changes i to i+j. Left shifting
  inserts j zero digits.
* If all coefficient sums through i are below 2^b, the
  digit at i of an addition is the sum at i. The analogous
  convolution statement for multiplication needs a bound on
  every coefficient **through** i. No assumption above i is
  needed. This follows by splitting off the multiple of
  2^(b(i+1)) and induction on the prefix length. Use the
  same theorem for scalar multiplication.
* A mask made of all ones on selected digits and zero elsewhere
  preserves exactly the selected digits. Prove by bit extensionality
  or by commuting shift and low-bit restriction with bitwise AND.
  When subtracting a correction use equality after adding the
  correction back and the no-carry addition lemma.

The polynomial version of prefix extraction in WarmCarry2752
on bramcohen/w9-warm-carry at f09c549faa is a useful starting
point. The menu lemma needs nonuniform coefficient bounds.

### WarmDemand2752

Define reachability R(fs,d,r) through at most d pushes. At
r=0 return true, at positive r with no levels return false.
For a stop return true. For a single action require d>0 and
some v in fs with R(fs,d−1,r−v). All residual subtractions
truncate at zero. For head h and tail ts define an auxiliary
predicate J for a repeated action by

    J(h,ts,0,r) = R(ts,0,r)
    J(h,ts,d+1,r) = R(ts,d+1,r) or J(h,ts,d,r−h.v).

This unrolls to the disjunction over j≤d of
R(ts,d−j,r−j·h.v). Stop at ceil(r/h.v) because reaching zero
already succeeds. The measure (length fs,d) decreases
lexicographically in the R recurrence after this unrolling.
Prove that failure implies all coefficients through d vanish
by induction using the degree increase of each push. For
r>0 prove that the packed support bit at 2(r−1) equals R.
The pilot definitions are in WarmLivePrune2752.lean at
985a91ff39 on bramcohen/w9-warm-live. The shift for r−v
fills the first v positions with ones to cover residual zero.

A schedule is a list of levels, each a list of (r,d) with r
strictly increasing. At each listed nonterminal require R and
check all outgoing requests. A request is covered if terminal,
unreachable, or listed at an allowance at least as large.
Check every root at D. A single edge requests d−1 at the same
level and a repeated edge requests d−j in the next level.
With strictly positive v the single request has smaller r.
An unreachable request cannot find a smaller live entry since
R is monotone in d. If it finds a larger entry, truncation
returns zero. Export this coverage alternative for each lookup.
Checking closure suffices even if the supplied schedule contains
superfluous live states.

### WarmMenuGrowth2752 and WarmMenuFields2752

Use the [uniform bound](WarmMenuBound2752.md) with a generic
terminal suffix and prove bounds on the sum over s,h at each
degree before maxima. Export the strict digit bounds at every
single-action partial sum and Horner stage j through degree
D−j. The order is child truncation, weighting, addition and
then the next push. Use the ordinary bound before applying
the fresh correction. After a coefficientwise maximum retain
only individual bounds.

Separately check [fields](WarmMenuFields2752.md), positive
levels, caps and policy range against the actual guide. The
policy equality linking direct and terminal prices is an
additional obligation. Range alone cannot identify that policy.
The growth proof needs only the scalar bounds on fields and
their level products. Use natural cross multiplication with
positive denominators for the finite checks.

### WarmLanes2752

Prove the [series identity](WarmSeries2752.md) at fixed front
and rear keys. Split at degree 12 as in [WarmLanes](WarmLanes2752.md).
Pass the two rounded factors to WarmFactor2752.fee_le, then the
packed fee and reversed dual to WarmFactor2752.middle at
f09c549faa. The hypotheses are p≤28, each rounded input ≤2^170
and a common length at most 1653000. Use a single restored
shift per complete dot. Maxima, debt, schedule rise and all
subtractions precede rounding. Keep this interface independent
of how the menu words are produced.

## Joining the modules

### WarmQuadrant2752

For a rear pass put L=floor(D/2)+2. Given flips u,v let
S be s or n−s and H be h or n−h. For a covered request prove
the following for n≤d and 0≤s,h≤n with S,H≤L−2.

    digit(word,53D+4,(d−n)L²+SL+H) = raw(fs,r,n,s,h).

Also require the guard row and column and invalid positions
to be zero. The front analogue has index (d−n)(D+1)+h and
width 51D+4. A terminal unit is at offset d whole planes.
For a child stored at k≥d shift right by k−d planes. In a
push the change d−1 to d cancels the degree increment. A
flipped axis exchanges zero and one increments. Isolate the
top plane for the correction at degree zero. For the paired
kernel, group terms by the marked increment before applying
the line shift.

Induct over completed levels, then increasing r within the
current level. Use demand coverage, the no-carry lemmas and
growth on each push. A repeated action needs an inner reverse
induction on j with allowance d−j. The one-step guards must
be cleared at every push stage. The lookup theorem is local
to a supplied cap and quadrant, so each group may use a
different schedule. Use the first kernel at 02d49dd8c4 and
the paired variant at d302e6a2ac on bramcohen/w9-warm-live.

### WarmCompose2752 and WarmPool2752

Reorder planes into increasing n. For a product through D use
inner strides D+1, copying only retained positions. A term at
total n≤D has S,H≤n, hence cannot wrap. A term above D already
starts past the retained prefix. The index reversals respect
products since (n₁+n₂)−(s₁+s₂)=(n₁−s₁)+(n₂−s₂), and likewise
for h. Therefore each factor needs only the same quadrant.
Never multiply the reverse-ordered words directly with a
one-step guard.

If the suffix has constant z and remaining terms T−z, compose
as zF+(T−z)A with the fresh and ordinary factors F,A. Only
the first push on a constant can have the discounted fee.
Use [the single-slot bank](WarmMenuShare2752.md) for the exact
caps. For any product split each factor at floor(D/2). Two
high factors have total degree above D. This leaves the all-low
term and one term per possible high factor. Sum those terms
for a given candidate before taking its maximum with other
candidates. Splitting maxima across candidates by addition
would require a new price comparison.

Use the unflipped coordinate whenever it is at most floor(D/2)
and the flipped coordinate otherwise, on each axis independently.
This assigns overlaps once. After extracting a digit, apply
the 42-bit raise for each missing degree using the original
load q. Identify the result with the proper masked candidate,
then take the prescribed key maxima and feed the lane theorem.

## Integration checks

Use one actual cap set and quadrant before generating the full
schedule. WarmTogether2752.lean at b7cdac3845 on
bramcohen/w9-warm-live combines the four fresh slots at load
12 and a near/far front for a 25-term fee test. At that load
the first three rear slots have equal ordinary and fresh
fields. A high-load probe must also test an unequal pair,
the maxima and a real scalar consumer.

The warm allocation is 2.0 thread-hours including system time,
2000000 additional source bytes and 8 GB per module. The
[split projection](WarmTrim2752.md) leaves 0.26 to 0.49
thread-hours under the 50% overhead scenario, about 9 to 17
microseconds per output position. This is a budget, not
a measured fit. Count each repeated kernel reduction and its
imports. The four-part decomposition proves an identity but
does not itself retain computed words between separate checks.
A production check must demonstrate reuse or account for
recomputation before expanding to all loads.
