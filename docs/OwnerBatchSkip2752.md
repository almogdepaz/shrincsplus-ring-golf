# Equal labels during the second signer pass

In the [callback trees](OwnerBatch2752.md), the fifteen instructions
starting at index `i+93` occur after the label test at right_out.
`OwnerBatch.skip_at` checks those instructions at all six addresses.
For a nonroot match (`x4 ≠ x6`), `OwnerBatch.nonroot` executes the
one-instruction branch to reuse at `i+108`. Only the PC changes.
The root takes the other branch to the two prefix comparisons.

For x4 equal to x6, `OwnerBatch.root_pair` assumes a 64-byte root
frame at x6 and two adjacent 64-byte child frames at x28, all
doubleword aligned and within memory. The code reads the root
STEP word and the two child START words, compares x17 and x18 to
the corresponding prefix ends and takes one of three paths.

| Condition | Next index | Instructions and cycles |
| --- | --- | ---: |
| Left pointer at or beyond the left end | Offer at `i+144` | 8 |
| Left inside, right at or beyond the right end | Offer at `i+144` | 14 |
| Both below their prefix ends | Right output at `i+85` | 15 |

All three paths preserve memory and every register except x8, x9
and x13. The loads and comparisons require no assumption on the
contents of the two records.

For pointers to 32-byte records at indices `l` and `r` relative
to the corresponding START addresses, `skipped_iff` gives the
natural-number test. Both `l < (STEP+1)/2` and `r < STEP/2` must
hold. The arithmetic handles odd STEP and zero STEP. The comparison
uses 64-bit addresses computed from zero-extended 32-bit fields.

Equivalently, `skipped_order` compares the later draw index
`max (2*l) (2*r+1)` with STEP. A pair whose later draw equals
STEP still goes to offer.
