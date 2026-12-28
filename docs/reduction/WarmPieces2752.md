# Packed single-slot measurements at 2,752

This checks the menu stage of [the production budget](WarmProduction2752.md).
The measured unit is one batch of roots at one slot, mode, degree and orientation.
A front batch needs one run. A rear batch needs the four independent runs in
[the exact split](WarmTrim2752.md). A successful run checks the demand
schedule and forces the packed root values. It does not check a combined
fee or the terminal inequality.

## Arithmetic

In WarmPacked2752, let t be the bit offset of the constant plane in a
reverse-ordered word w. Write z for the word with all bits below t cleared.
For corresponding ordinary and fresh row multipliers a and u with u ≤ a,
the corrected product is

    w a − ((w >> t) (a − u) << t) = (w − z) a + z u.

The right side is additive and homogeneous in the pair (a,u). This permits
pairing two coefficients horizontally before the multiplication by w, then
combining the two corrected rows in the required vertical order. When the
second pair is four times the first, a two-bit shift suffices. The test
includes both the ordinary and fresh multipliers. With no fresh correction
take u = a. WarmPacked2752.packed_eq proves equality to directPush in
both orientations of each axis for every pad at least 12.

## Reproduction

Run from the repository root.

```sh
python3 -I -B docs/reduction/scripts/warm_pieces_2752.py
python3 -I -B docs/reduction/scripts/warm_pieces_2752.py --list 28
python3 -I -B docs/reduction/scripts/warm_pieces_2752.py --probe 28-28-s8f-b0-g0
```

The default compares the generated source with WarmRegistry2752.
The optional `--emit` regenerates it. A piece name gives q, degree,
slot (optional far, then f for fresh or o for ordinary), zero-based
batch and orientation. The orientation index is twice the flip of s
plus the flip of h. The generated table uses the original authority
for each root and chooses a compatible pass of at least the requested
degree by checking both signatures. The higher degree can thus serve
a lower request through WarmRepack2752. The default empty pass remains
subject to the same coverage checks as any other pass.

The two reference remainders are from WarmNearQ28.lean
and WarmCap28S8.lean on bramcohen/w9-warm-live. Other probes check the strict
upper bound on the remainder only to force evaluation in the kernel.
No remainder is used to infer equality of packed words.

## Local checks

The [q12 example](scripts/WarmFeeProbe2752.lean) uses the generated books
instead of literal plans. With the fixed policy and cap word in the file,
the guarded raw fee equals the displayed integer. This uses a single
nonzero s=4, p=4, y=0 cell. The local check including elaboration of
the registry used 1.56 GB and 8.51 CPU seconds.

At q=28 all 75 pieces passed the local checks, with 246.69 user plus
system CPU seconds in total. The largest RSS was 5,519,851,520 bytes
at slot 8, fresh, degree 28, orientation 2. Each piece ran as a separate
one-thread Lean process with a shared local import of the concatenated
Init modules. These are development measurements. A production build
also pays for the downstream joins and proof imports.
