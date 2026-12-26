# Shared batch combiner

`TopCombine.Flow` covers the HT3 and callback layouts of
`generators/ht3_image_2752.py::_batch`. The HT3 case uses the original
word offsets from the tree entry. The callback case uses offsets from
`matched` and includes the fifteen words of the root prefix guard.
`OwnerLoop.flow` checks the 48 words at all six callback sites in
`Signer.image`.

The shared row, scan and append proofs decode the two layouts separately
at each instruction, including the actual branch displacements and the
one-cycle charge. The HT3 signatures specialize these proofs to the
original 33 words. In the callback case, the row comparison on equal
labels ends at the guard, 93 words from matched. The lookup starts at
reuse, 108 words from matched. A failed lookup returns to matched,
while appending either a new or reused pointer continues at right_out
or filter. The guard code itself is covered separately by OwnerBatch.
