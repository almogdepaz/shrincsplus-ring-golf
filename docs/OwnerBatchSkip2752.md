# Equal labels during the second signer pass

In the [callback trees](OwnerBatch2752.md), the fifteen instructions
starting at index `i+93` occur after the label test at right_out.
`OwnerBatch.skip_at` checks those instructions at all six addresses.
For a nonroot match (`x4 ≠ x6`), `OwnerBatch.nonroot` executes the
one-instruction branch to reuse at `i+108`. Only the PC changes.
The root takes the other branch to the two prefix comparisons.
