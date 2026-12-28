# Execution order and the strict 2,752 signing moment

**The present order misses the fresh budget even in mean** under the
independent fresh search model with full physical attempt charges.
At width 16 and retry level zero a lower bound is 16030.54, against
15513.45 allowed. This concerns the mean with the specified retry
multiplier, not a lower bound on the final contest score. The proof
uses no lower estimate of a failed upper search's cost.

The direct re-evaluation of the four affine prices in physical order
gives 101877.083 against 65536. A perfect cache of all three lower
leaf builds would change that calculation to 65457.785, but the
digest generally changes all three tree keys at the next attempt.
Moving the owner search earlier has a data dependency described below.

## 1. The input needed for owner acceptance

The launch in [attached](../../generators/sign_image_2752.py) goes
through HT2, HT1, HT0, then the ring and the owner. For the owner
the gate compares a quotient modulo 54398 with TARGET. The value at
TARGET is the remainder of the **opposite HT0 tip at the last
descent step**, by [Signer slots §4.2](Uniform2754WorkerThreeSignerSlots.md).
It is not computed from the HT0 root alone. By
[Selection §2](Uniform2754WorkerThreeSelection.md) the tip packet
contains its list nonce, one of eight possibilities at HT0. The
successful upper search selects the path, including this nonce.

One can construct the owner lists or even collect candidate replies
without that carry. One cannot decide the same first accepted offer
or the same exhaustion event by testing against an arbitrary carry.
The eight replies need not have the same residue. Precomputing
one sibling leaf pays for obtaining leaf data but does not determine
the selected nonce. The analogous dependencies recur at the upper
handoffs. Thus route A cannot be implemented by permuting these
routines. A different rule fixing the sibling in advance would
need new supply, pricing and image proofs. The numerical target
for actually implementing the owner-first model is 65470.143
on the landed rows, with 65.857 spare. The earlier 114 margin used
different fees.

## 2. Conditional law and the two owner outcomes

Fix an accepted fresh digest, the initial history and width 16.
For this section use the full Attempt.pay model of
[DigestStep](../../src/Uniform2752DigestStep.lean). Put
u = Uq 1 = 20389.625138. Include all operations of the attempt
apart from its scan. Assume full execution to the decision and
the usual fresh conditional laws detailed in §3. An owner miss
by offer exhaustion retries, with multiplier u.

Let H be the cost of the three lower searches including their
leaf builds, B the owner cost, G the event that the lower
searches succeed, and F the event that the owner fails. Keep
only the contributions on G. On a successful owner the charge
is at least R^(B+H). On a retrying owner it is at least
R^(B+H) u. Here R = 2^(16/3744996). In the notation of a
conditional averaging lemma, let X contain the owner outcome
and B, on G. Put

    K(X) = E[R^H | X,G].

The payment on G, ignoring further opening costs, is therefore
R^B K(X) on success and R^B u K(X) on retry, inside the
conditional expectation. At every supported X,

    K(X) ≥ R^2058505 > 442,

by [LowerLeaf.All.build and prices](../../src/LowerLeafBridge.lean).
The owner-first failure allowance corresponds to R^1128 < 1.004.
Thus conditioning on the owner outcome cannot prove the required
failure comparison. Conditioning on success only leaves the
failure contribution unpaid. This argument also applies after
integrating extra path coordinates at fixed owner data.

The following lower bound rules out compensating for the discrepancy
by slack elsewhere in **this fresh expectation**. It works by
conditioning in execution order. No independence between H and X
is needed. Each lower factor holds for every fixed previous successful
history in the fresh model, including the incoming carry.

## 3. Fresh model and a lower bound on child reads

Use [the HT shapes](../../src/Uniform2752Trees.lean) and the width-16
[owner shape](../../src/Uniform2754Owner.lean). For each search
use a full array of independent answers indexed by site and output
ordinal. Each site has its capped list. A join compares residues
of its children's answers in alternating order. A node's output
answers are distinct coordinates from the child coordinates used
to decide which pairs to emit. On shortages continue the *accounting
experiment* with the same arrays and cap the number of reads at
twice the child width. Only its behavior off the bad event is
used as a physical lower bound.

The local input to this estimate is the following fresh law.

* Full arrays as above can be exposed up to the first obstruction.
  At each join a pair from different children has match probability
  at most 1/m + 2^−119 for modulus m. Indeed the low 119 or
  120 bits are uniform and each residue class has at most the
  ceiling of the average number of inputs. For the menu m = 1.
* With probability at least 1−10^−4 all capped lists fill and
  no relevant full-label collision occurs. This event is on
  the internal arrays, independent of the offer replies. On
  it the physical prefix agrees with the alternating scan.
* The successive root answers are independent uniforms on this
  prefix. Their classifications have the strict probabilities
  at the current carry. Conditional on all earlier phases, the
  same hypotheses hold for the next fresh phase.

These are weaker loss requirements than the strict tape inputs.
To obtain the arrays from fresh physical packets, assign each new
answer at the next unused ordinal of its site. Before any shortage
or collision the two children identify the pair and the cursor
consumes it once. Packet separation and the nonce fields are in
[Selection §§2–3](Uniform2754WorkerThreeSelection.md). For the
private chains use [Owner coupling §§2–3](FSOwnerCoupling2752.md).
Exposing the full internal lists first in the mathematical
experiment does not change a lazy prefix. Pad unused entries
independently. Root inputs are distinct on good lists, so one
can use an independent sequence of root answers. No conditioning
on successful list filling is used in the calculation of mean
reads below.

For the stated loss tolerance, [JoinTails.pair_bound](../../src/Uniform2752JoinTails.lean)
gives less than 2^−41 at each charged HT join on uniform residues.
For the at most 255 charged sites the union costs less than
255·2^−41. For non-power-of-two moduli couple the low-bit remainder
to a uniform residue with mismatch at most m/2^119 per entry
by retaining equal-sized full classes. Even 255·2·10988·512/2^119
is negligible here. Modulus-one joins fill by valid_ht. For full
value collisions the low bits alone give a union bound of
2000·10988²/2^119 over nonroot lists, using at most 2000 sites
per HT. For the owner use the expanded loss bound, below 10^−4.
These simple union bounds leave substantial room. They require
unread search coordinates and do not assert freshness at arbitrary
repeated histories.

### Survival through one join

For a join asked to deliver T outputs, suppose with respect to the
current law that

    Pr(T > i) ≥ 1−c i  for all natural i.

Suppose T is independent of the site's comparison arrays. Write
n for each child cap and z = c (1/m + 2^−119). To request item
i+1 from the left one must still be seeking output after i left
and i right items. The corresponding test on the right uses
i+1 left and i right. For i < n the number D of discovered matches
is a sum over the entire corresponding rectangle. Therefore for
side e = 0,1 the child demand T_e has

    Pr(T_e > i) = E[Pr(T > D | D)] ≥ max(0, 1−z i(i+e)).

Only linearity of expectation within the rectangle is needed.
Use the sum of these bounds over 0 ≤ i < n for the expected
child reads. For the recursive call pass the slope

    c_e = max(1/n, max_{1≤i<n} min(1,z i(i+e))/i).

The 1/n also covers all i ≥ n. The induction applies because
each child demand was determined using its own output labels
and arrays above it. Its own comparison uses the next level
of arrays below it. This separation is why the proof works
on the full padded experiment before discarding bad arrays.

Sum the child reads over the tree, weighting an HT0 tip one,
an HT1 or HT2 tip two, and the two private owner levels eight.
All other edges have weight one. These are calls for newly
delivered entries. The private menu uses exactly the indicated
first-use prefixes by [Owner count §2](FSOwnerCount2752.md).
Write L for this weighted total, excluding fixed construction
and root calls.

## 4. Weight by the offer charge

Use r = 1 + 296/10^8 < R. The script checks r^234063 < 2
and 16·234063 > 3744996. For each phase let h be KH·NS/2^144
from [the strict bridge](../../src/Uniform2752BridgeStrict.lean),
N its offer limit and y = r(1−h). Ignore early refusal stopping
temporarily. Assign mass h r y^(k−1) to a first screened hit
at k = 1,…,N. For the owner only, also assign mass u y^N
to no hit through N, taking T = N in this case. For the upper
searches assign zero to no hit. The total is

    M = h r (1−y^N)/(1−y) + [owner] u y^N.

Normalize by M. The rescaled root demand now satisfies the
survival hypothesis with c = 1/64000 in every phase. Indeed
h r/M ≤ c, y < 1 and N c ≥ 1. For i < N at most i of the hit
atoms have been removed and the exhaustion atom remains. This
reweighting touches no internal array.

By Bernoulli, r^L ≥ 1+(r−1)L. The latter affine expression is
less than two even at the full first-list cap in each phase.
Write l for the lower mean read count from §3. Discarding all
bad arrays subtracts at most 2·10^−4 M because the arrays are
independent of the weighting. To account for early refusal
stopping discard the event of 14 unscreened hits before the
first screened hit. Its original probability is bounded by
((NX−NS)/NX)^14 by looking only at true hits. Multiplying by
u r^N gives less than 10^−25 at all four phases. Thus a lower
factor with fixed build count b is

    r^b · (M · (1+(r−1)l − 2·10^−4) − 2·10^−25).

| Phase | Fixed b | Floor of l | Factor, rounded |
|---|---:|---:|---:|
| HT2 | 570411 | 32115 | 7.086853 |
| HT1 | 917683 | 36003 | 20.039541 |
| HT0 | 570411 | 31327 | 7.078129 |
| Owner 16 | 780143 | 21435 | 15.947351 |

Multiply in conditional expectation order. On entry to the
owner the final factor is a lower bound including its retry
term at every incoming carry. On entering HT0 keep only its
success branch, whose expected exponential cost with the
success indicator is at least its factor. Apply the same
argument at HT1 and HT2. Any additional costs on these paths
and contributions on omitted events are nonnegative. The
product exceeds **16030**, while S.z 1 · S.fresh (S.Uq 1)
is below **15514**. This is a contradiction to the fresh
Budget field with these laws. It is independent of how the
joint samples are rearranged into Table and auxiliary draws.
It also shows why conditioning only on a first owner draw is
insufficient. The full-attempt premise matters, as does the
absence of previous lower builds at level zero.

## 5. Whole-sheet comparisons

Use the notation of [Owner upper §§1,4](FSOwnerUpper2752.md).
Reproduce every U entry with the strict row witnesses and
the [2,752 recurrence](../../scripts/budget2752/sheet2752.py).
At each j from 25 down to zero keep u = U(j+1), solve for the
current level by dividing the constant term by one minus the
skip coefficient, take an upward multiple of 10^−6 and enforce
a minimum of one. Start at U(26) = 1. Report z 0 · zr · U(0).

For route B let Z be the width average of z w.row and P =
A₁ A₂ A₃. The fresh part inside the acceptance bracket changes
from the sheet order to

    P Z Sr₀ zT 3 + d₃ u,
    d₀ = Z f₀,    d_i = A_i d_(i−1) + f_i,    i = 1,2,3.

Here d_i is the retry coefficient, unrelated to the sibling
cost in Owner upper. The old term and scan bounds are left
unchanged to isolate the effect. As a sensitivity check also
remove the old term altogether. Neither case asserts an old
attempt theorem in the physical order.

For route C consider an optimistic accounting experiment.
Remove each lower leaf build from the cost of a retry which
has already reached it. Keep the successful path fully paid.
If D_i is the exponential factor credited for that build,
replace the recursion by d_i = (A_i d_(i−1) + f_i)/D_i.
Use D_i = r raised to its leaf count, so the total divisor
is about 442.821. Also test D_i = A_i to illustrate crediting
the full successful prices. These are sensitivity calculations,
not cache implementations.

| Calculation | Moment |
|---|---:|
| A, sheet as landed | 65470.143 |
| B, reversed fresh composition | 101877.083 |
| B, with old term zero | 101861.405 |
| C, all reached leaf builds credited on retries | 65457.785 |
| C, full successful factors credited | 65424.852 |

Even multiplying the entire reversed retry coefficient by
0.9 gives 96481.615. A multiplier of 0.006 gives 65545.455
and 0.005 gives 65521.997. In this calculation one must
eliminate over 99.4% of the reversed retry coefficient to
meet 65536.

### Which builds can be reused?

The three lower tree identifiers are the position shifted
right by 28, 19 and 9 respectively. The [upper inputs](Uniform2754WorkerThreeUpperInputs.md)
give stability at a fixed identifier. The launch reloads the
position of the new digest. A different identifier changes
the addressed requests. In particular, one can cache all
three builds from a prior position only if the suffix s.2
agrees. This is exactly used, excluded in fresh mode.
Sharing even HT2 requires the same last coordinate.

By [last_le and suffix_le](../../src/Uniform2754CallsCensus.lean)
with the [strict digest caps](../../src/Uniform2752DigestStep.lean),
for a fixed previous position the mass of sharing HT2 is at
most acc · 6/2160 and that of sharing all three is at most
acc · 36/(2160·4992·512). At j previous positions take a
union bound. Even at 25 the first ratio to acc is below 7%.
In particular most new digests passing the gate share no
build at all, and a fresh one always requires a new HT0.
These are mass bounds, not bounds on the cost-weighted
fraction of retries. They rule out the premise of the
blanket credit. A single common setup charge outside fresh
can pay only for work common to the subsequent positions.
The common HT3 setup already has its own row.

## 6. Reproduction and scope

    python3 -I -B docs/reduction/scripts/fs_owner_order.py

The [checker](scripts/fs_owner_order.py) takes the HT shapes
from the public [shape transcription](../../scripts/budget2752/shapes2752.py),
the width-16 menu sizes from the owner profile, and the strict
sheet and bridge numbers from source. Power intervals use
repeated squaring on a 10^−36 grid with directed rounding.
The lower comparison uses the lower endpoint for the
exhaustion term and the upper endpoint in the subtraction
for the success sum. All comparisons use rationals. Decimal
printing is for inspection. The image correspondence and
fresh conditional laws are mathematical inputs, not Python
tests. A change of execution order, retry semantics or
accounting needs its own application of the estimate.
