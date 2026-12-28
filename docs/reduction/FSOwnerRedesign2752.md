# Longer searches at 2,752 bytes

**Candidate for a new signer.** The strict signing moment in physical
order is at most **65505.499** under the fresh stage laws below.
This leaves 30.501 against 65536. The changes are confined to search
limits, local refusal exits and retry routing. Keygen, verification, the owner target,
all serialized fields, the refusal threshold and the 2,752-byte
length stay fixed. The installed image still has the obstruction in
[Owner order](FSOwnerOrder2752.md). This is a paper estimate and proof
plan. No new image or unconditional security result is claimed.

## Changes to the image

* In [owner_image_2752](../../generators/owner_image_2752.py)
  use OFFERS = 1150000 and start every profile with
  (128,12250), (512,2640), (512,1250). Keep the lower rows and
  the pair data. In [ht3_image_2752](../../generators/ht3_image_2752.py)
  change just the first three output limits of ROWS[0] to
  1100000, 11800, 2540. In particular ROWS[3] is unchanged.
* In [sign_image_2752](../../generators/sign_image_2752.py)
  retain both bitmaps. Add a log of failed HT0 and owner addresses,
  local to this sign. Skip a digest if it matches either bitmap or
  any logged failure. Record only on retry. Keep the exhaustion and successful HALTs. For example, use a counter and 26 words from 0x58200
  through 0x582d7, after BLOCK3 and before BLOCK2. Clear the counter
  on entry. At each HT0 or owner miss append respectively 2(p >> 9)
  or 2p+1 using the position at 4320. At most 26 appends are possible.
  After the bitmap tests and before incrementing PAID reconstruct p
  by [packCoords](../../src/SignHistoryAttached.lean) on the low
  nine bits at 4160 and x16,x13,x12. Compare both keys against the
  occupied prefix. On a hit take restore_target with the advanced
  scan counter. Preserve all registers needed by each continuation.
  Use distinct handler labels for the two kinds of miss. No new
  HASH call is needed.
* In the callback arm of _offer change the equality branch
  following subtraction of four from return to miss. Apply it
  to all three owner trees and all three signing HT trees. On
  refusal 14 the judge still returns 4, but the tree returns 0
  and records its own failure on the normal retry path. Without
  this change the caller rejects the entire signature, a case
  the exhaustion recurrence does not pay for. Include such zeros
  in every local failure set. The rate already charges q^14 with
  a full retry continuation. No accepted word or format test
  changes, and the callback-free keygen tree is untouched.
* Regenerate the PC layout and revisit all immediate loads, frame
  ranges, code and cycle bounds. In particular the old abstract
  10988 maximum child width needs to become at least 12250.
  List indices still fit 14 bits. The one-past entry addresses
  at owner widths 16, 32, 64 and HT0 are 0x4c9520, 0x4e3c20,
  0x562520 and 0x77e980, all below 0xfcf000.

The union cost of the history test is covered by j · acc / 360
since every exclusion fixes at least d, the last coordinate
([Owner order §5](FSOwnerOrder2752.md)). Fix all shared setup and
WOTS data. Use the disjoint address blocks of
[Failure scope §2](Uniform2754WorkerThreeFailureScope.md) and a new
digest index on each scan. An eligible paid visit has a fresh owner
block. Otherwise an earlier visit at the same p either succeeded,
ending the run, or failed and excluded it. Among HT2, HT1 and HT0
any previously visited blocks form an initial segment. Each must
have succeeded, since its failure would now exclude this address.
The same selected values and carry recur by
[Upper inputs §§5–6](Uniform2754WorkerThreeUpperInputs.md).
All remaining blocks are fresh. This conditional law needs the
usual retained-prefix hypothesis, with the log determined by the
exposed blocks. No conditioning on a future successful sign is
allowed when pricing the moment.

## Calling limits

Apply [Owner count §§2–3](FSOwnerCount2752.md) to the new capacities.
C includes every menu fill. J is the extra internal list cap, even
on arbitrary duplicate and veto paths. The last column includes
the old reserve of 96 and one optional replay.

| Width | C | J | OwnerRun work C + J + 1150000 | Including fixed and 97 |
|---:|---:|---:|---:|---:|
| 16 | 63876 | 45060 | 1258936 | 2039176 |
| 32 | 70244 | 47652 | 1267896 | 2061967 |
| 64 | 89220 | 50116 | 1289336 | 2096726 |

Hence sheet row 1, 2 or 3 plus 1250000 blocks covers the entire
owner phase. For HT0 the double internal list and single tips cost
192352 at most. With 570411 setup and 1100000 offers this is
1862763, covered by 1870411. With rows 10, 11 and 7 a paid body
costs at most 8278795 blocks, or 215248670 over 26 bodies, in
addition to scan and setup. This deterministic upper bound is
looser than the cutoff. The moment controls the tail.
No path needs a speculative sibling build before its supplying tree.
This uses the same path and reveal accounting as the successful sheet.

## Two nested prefixes

For i = 0 (owner) or 1 (HT0), write O for the old offer limit, N
for the new one, h = 128070 NS / 2^144 and q = Q / 10^7 from
[BridgeStrict](../../src/Uniform2752BridgeStrict.lean). Put
B = 2^−19 or 2^−23 respectively. Use the arrays of
[Local rows §§2–4](Uniform2754WorkerThreeLocalRows.md), indexed
by output ordinal, with the enlarged capacities. Project to the old
arrays by taking prefixes at **every** site. Use identical offer
words on corresponding first-pass pairs. For each fixed target
the independent offer tape has the same h and refusal bound q.

On old good arrays the first O offers are available without a second
pass. Up to that point, or earlier termination, both searches make
the same demands. Induct on the lazy reads. The alternating pair
order within the old child square is a prefix of the enlarged one.
Before the old root count is attained no site needs to cross its old
limit, since that would cause a first-pass shortage. Hence all
operands, whole-value comparisons, callback results and selected
links agree up to that boundary, modulo the new memory offsets.
This argument does not assert that two completed second lists agree.

Use L = 39/2^36 + 2^−79 or 2^−33 + 2^−85 for old shortages and
all enlarged repeat events. The enlarged list pair counts are below
2^30 and 2^29 respectively. The unchanged owner quarter and half
counts from [Shortage](../../src/Uniform2754Shortage.lean) fit the
same allowance. The full-value repeat charges use at most 2^−119
per pair. The old shortage bounds already include the HT residue
correction. The checker verifies L + (1−h)^O + q^14 < B.
Thus extra success cost is bounded by the entire new worst-case
factor times B, in addition to the old success bound. This allows
any outcome on old defects. The old success bound is only required
on the old good prefix, with its original unconditioned measure.

For failure use the sharper rate

    F = L + (1−h)^N + q^14 + B / 8192.

Indeed outside the L events, if the larger arrays are short, at
least O offers are available. A miss needs no issue on the first
O draws or fourteen initial hit refusals. For every fixed array
with the old prefix available, those O distinct offer requests
have independent answers. Therefore the no-issue contribution
on enlarged shortages is at most (1−h)^O times the probability
of such a shortage. On larger good arrays use N. Count the
refusal event once across both cases. A completed second pass can
only rescue a first-pass failure. The proof keeps the x26 veto
inside the repeat allowance.

The changed joins have the following integer certificates for
[byModulus](../../src/Uniform2752CapCheck.lean). The checker
uses target minus one for T. The bound per join is 1023/2^(e+10)
by [modulus_sound](../../src/Uniform2752CapSound.lean).

| Modulus | Child | Target | mn | zn | f | e |
|---:|---:|---:|---:|---:|---:|---:|
|128|12250|1150000|754068|4068|373|40|
|512|2640|12250|29669|3826|95|40|
|512|1250|2640|12814|3680|95|29|
|256|616|1250|12960|3630|95|17|
|16|162|1250|84098|3810|95|24|
|124|11800|1100000|747027|4068|369|40|
|512|2540|11800|25827|3898|95|25|
|512|1214|2540|12081|3719|95|19|

Only the first four depths for owner and first three for HT0 can
newly fail. Sum with multiplicities 1,2,4,8 or 1,2,4 and add
23600 · 124 / 2^120 for incomplete HT0 residue blocks. Each
sum is below 1/8192. No independence among the joins is needed.

## Physical recurrence and remaining proof obligations

Use the strict sheet z and Sr of [Owner order §5](FSOwnerOrder2752.md).
Let Z be the existing weighted owner price, r the block factor,
D₀ = Z r^1250000 and D₁ = r^1870411. Use upward witnesses for
the powers. Set

    a₀ = Z Sr₀ + D₀ B₀,       f₀ = D₀ F₀,
    a₁ = z₄ Sr₁ + D₁ B₁,      f₁ = D₁ F₁.

For i = 2,3 keep aᵢ = z_(3+i) Srᵢ and use
fᵢ = z_(8+i) (2^(−BITSᵢ) + qᵢ^14). Sibling costs for a lower
phase launched in advance are unnecessary in this order. Starting
at y = z₇, replace y by aᵢ y + fᵢ u for i = 0,1,2,3 in that
order, where u is the next paid level. This puts HT2 outermost.
First do this per digest with its actual owner width. All upper
bounds are uniform in position, target and width. Hence averaging
over the digest only replaces the single owner factor by Z.
One may drop the history restriction on the nonnegative paid
contribution before averaging. The strict width weights sum to one.

Write Yᵢ for the result after step i, with Y₋₁ = z₇. For a
previously successful HT phase use its entire hard factor

    H₁ = r^1870411,   H₂ = z₁₀,   H₃ = z₁₁.

A prefix ending just above i leaves the fresh tail through i.
Per prior position the mass relative to acc for such sharing is
bounded by

    m₂ = 6/2160,   m₁ = m₂/512,   m₀ = m₂ · 6/(4992 · 512).

These correspond respectively to matching d, (c,d), (b,c,d).
Use [last_mass and suffix_mass](../../src/Uniform2754CallsCensus.lean).
The middle formula follows since rawMass is independent of c,
which has 512 equally weighted possibilities at fixed b,d.
On these restricted sets replace Z by the largest owner factor,
at most 6Z/5. This increases each Yᵢ by at most 6/5 by nonnegativity.
Use a union bound over the j old positions in each stratum. Paying
the unrestricted fresh calculation in full as well gives the bound

    yⱼ(u) = Y₃ + (6j/5) Σ_(i=0..2) mᵢ Yᵢ ∏_(k=i+1..3) Hₖ.

This overcounts mass but requires no independence among previous
positions. If a repeated search truncates, charge its full cap
and the unused continuation, which is at least one. Its completed
deterministic success cannot turn into a retry. For the fresh tail
use the bounds uniform in the repeated outputs. For exhaustion
alone the new conditional retry probability is bounded by acc
times the sum of the four fresh rates, since previously successful
blocks cannot fail. Thus the original [Retry §1](Uniform2754WorkerThreeRetry.md)
ceiling and skip allowance continue to suffice.

With u₂₆ = 1, take uⱼ to be the upward millionth rounding of

    zr acc yⱼ(u_(j+1)) / (1 − zr (1 − acc + acc j/360)).

This covers the scan self-loop. All levels exceed one.
The checker gives F₀ < 1.465 · 10^−9 and F₁ < 2.763 · 10^−9.
The resulting z₀ zr u₀ is 65505.498629 rounded up.

## Which distribution is used

**Why the cheaper 65486.861 is excluded.** Omitting the extra
sum corresponds to blocking a whole d after every failure.
Suppose the first visit at (a,b,c,d) succeeds through HT0 but
the owner fails. The next digest can select (a′,b,c,d) with a′
different and a successful owner. All four addresses of this
second position can be outside their respective failure sets.
Yet the proposed d test skips it. This invalidates item 3 of
[Issue log §4](Uniform2754WorkerThreeIssueLog.md) and hence
the first-present identification in §5.2. Charging a top failure
would contradict the recorded top success. Even conditional on
the same fixed failure sets, the published salt index and position
may now change. This can change the width, route, openings,
nonces, quotients and authentication data. It also changes which
later digest cells and tree inputs are examined. The secret,
public key and random hash table themselves have the same law.
An adaptive public query transcript need not have the same law
once different signatures are supplied. There is no justified
zero adjustment to the guide prices for this variant.

**Exact log with extended caps.** Compare first to the extended
signer without the added log. A log hit would repeat a completed
zero with the same higher choices, address and input. It cannot
supply a successful signature. The skip consumes the same digest
and saves a paid slot and the corresponding internal calls.
On common issuing runs the salt and complete returned bytes agree
at fixed table. Exhaustion or cutoff can change whether an issue
is reached. Use the all-message completeness restriction of
[Issue log §§2,5](Uniform2754WorkerThreeIssueLog.md) on the
new signer itself. No equality of conditioned measures is needed.
Internal queries do not mutate the fixed hash table.

Compared with the installed smaller caps, additional pairs and
offer words can be examined. The first successful pair, mask
membership, accepted word, selected path and signature can all
change on exceptional prefixes. After a different HT0 choice
even the owner carry can change. Hence one must rebuild the
failure sets and conditional histories at the new caps. Do not
transport a fixed success mask from the installed image.

1. For each new HT field use the existential completed-zero test
   of [Failure scope §§2–3](Uniform2754WorkerThreeFailureScope.md),
   and for the leaf use the isolated owner bit with the enlarged
   constants. Same-row replacement still preserves other bits,
   since each test already allows every extension there. Selection
   order and log tests use only earlier information. Higher
   choices at a fixed address still agree across launches.
   The bounds above give the two changed local rows below their
   old shares. The upper two rows are unchanged. Thus the
   seven moment inequalities use the same allowances.
2. With these sets a log hit is outside K(f) by the recorded
   branch or leaf failure, just as bitmap hits are outside by the
   suffix or top failure. Every earlier index of an issuing sign
   is therefore absent in the option sequence and the issued one
   is present. This recovers the same first-present rule for each
   fixed usable mask. The digest multiplicities, salt starts and
   message fibres at that mask are unchanged.
3. At fixed exterior, partition by the **new** ordered examined
   records, including refused offers, as in
   [Upper law §§3,5](Uniform2754WorkerThreeUpperLaw.md) and
   [Replay law](Uniform2754WorkerThreeReplayLaw.md). A fixed
   complete record still tests exactly its listed replies, with
   repeats counted once. Induction uses the deterministic new
   limits and the log computed from earlier returns. Unread
   coordinates remain product draws before any further restriction.
   The owner normalization still permutes the same packet classes.
   Retain the original mass of each record and the actual newly
   selected opening. Neither the opening nor the nonce is assumed
   uniform. At a repeated address one completed record suffices.
4. Under these interfaces the incremental **allowance** for each
   of [three-grid](ThreeGridPriceSoundness.md),
   [late direct](LateDirectReferee.md) and
   [warm](WarmCharge2752.md) is zero. The grid reads the guide
   load, date, width and rank or marker laws. The late operator
   reads the degree split, active count, block and carry state.
   The warm walk reads the same 28 guide loads, widths and
   cut 26. Their ticket supply uses the fixed-mask option law
   and the conditioned records above. None counts failed internal
   lookups as additional published tickets or takes the number
   of search offers as a grid parameter. This preserves existing
   bounds and existing open comparisons, including any guide
   deficit. It does not imply equality of physical expectations.
   The [keygen moment](KeygenScanMoment.md) is unchanged pointwise
   since keygen uses ROWS[3] and never enters the sign scan.

The application still needs new image, preservation, cutoff,
cycle and completeness proofs and verification of the conditional
stage laws. In particular the changed history predicate must be
propagated through the scan and retention lemmas. The arithmetic
does not certify the full security field.

## Open image and law inputs

[Image interfaces](FSOwnerImage2752.md) give the proposed
statements and an in-memory candidate. The following links
also matter for the obstruction on the installed signer.

1. For each reached HT2, HT1, HT0 prove the actual call first
   executes the full 570411, 917683, 570411 leaf build respectively.
   Use the Exact field of [LowerLeafBridge](../../src/LowerLeafBridge.lean)
   and its execution cut before the first tip. An upper cost
   allowance alone does not prove a lower bound.
2. For the old owner profiles the shortage coefficients in
   units 1023/2^46 are 7+8·4, 7+8+16/8 and
   7+8+16/2+32/8 by [Shortage](../../src/Uniform2754Shortage.lean).
   Even adding 2^36/2^119 for repeats leaves each below 10^−4.
   The layout checker checks these comparisons and the pair counts.
   Application to the actual prefix needs the coupling.
3. Prove the fresh-array and stopped-prefix laws of Owner order §3.
   For any t < CT, write x = (k·CT+t)NX + j. Each 0 ≤ k < KH
   and screened j < NX gives one accepted low-144-bit x since
   KH·CT·NX ≤ 2^144. Conversely quotient and remainder recover
   exactly these choices. Thus h = KH·NS/2^144 is equality at
   every fixed carry on a uniform offer. The upper bound on h
   is needed for the obstruction's exhaustion lower bound, the
   lower bound for the extended search's failure upper bound.
   Distinguish the unscreened match probability KH·NX/2^144.
4. Prove the complete ECALL reachability split in Owner count §1,
   including called aliases and the earlier sites such as 0x268c
   and 0x2c54. A listing of instruction words alone does not
   exclude entry into another HASH routine during an owner visit.
5. Prove that no lower HT search reads a cell in the current
   owner search block. Apply fresh_positions and upper_unique
   with actual headers and operands as in [Owner coupling §1](FSOwnerCoupling2752.md).
   Include the fixed build, previous paid visits and auxiliary
   conditioning. This is disjointness of oracle packets, distinct
   from the RAM frame assertions.

## Other proposals and reproduction

Fixing the owner target before the HT0 search or selecting the
opposite nonce afterwards would need a new consistency proof.
Testing against a preliminary remainder can select a word that
fails the verifier equation for the final opposite tip. Restricting
the later search to that nonce also changes the available pairs.
The 65470.143 owner-first calculation is conditional on unchanged
supply and prices. Neither permutation supplies that calculation
with the existing checks. No security or cost certificate follows
for these variants.

In the sensitivity model of Owner order, crediting just HT2 and
HT1 leaf builds on retries gives 65691.722440. Crediting both full
success factors gives 65553.131998. Even the latter exceeds the
gate, before checking that the two keys agree.

    python3 -I -B docs/reduction/scripts/fs_owner_redesign.py

The [checker](scripts/fs_owner_redesign.py) uses integer certificate
comparisons and rational pricing. Decimal output is for inspection.
