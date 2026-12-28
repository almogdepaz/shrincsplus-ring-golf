# A full marker charge repeats on rare traces

**Paper obstruction.** At the positive replay table the original grid costs over 7,634 μG at (i,j,k)=(10,27,0) from one shape and census. All four used cold labels are in B. Removing A alone leaves this term. The cause is the way the grid charges a nonempty trace. This is a statement about the proof price only.

Run `python3 -I -B docs/reduction/scripts/three_grid_marked.py`. Columns after the row are the lower charge with ordinary and near in A, the lower charge with both in B, and the cell booking. Far and middle are always in B. All assertions use fractions.

## One trace is enough

Use shape 2 and the zero restart. Orient bit 27 to zero. Far and middle have generation one. Both use the target owner, follow its first eighteen turns and visit the sibling at 18. Write y for the ten-bit target suffix to 28, even in this orientation. To land at the two prescribed sites at 29 the eleven-bit helper suffixes must be 2y+1028 and 2y+1027 modulo 2049. For 511 of the 512 possible y both residues lie below 2048 with leading bit opposite the first bit of y. Each thus supplies a nonempty trace ending cold. Their sites at 28 satisfy the original miss by the same preimage check as in [the direct calculation](ThreeGridDirect.md).

[Guide.restrict](../../src/Uniform2754ChainThreeTrace.lean) preserves the account and [resize](../../src/Uniform2754ChainThreeTight.lean) preserves a nonempty cold marked account. With N=w·2²⁸ each such trace in B therefore receives

    ceil(2N/2049)/(2N) · 6/1024.

The first factor is [laneRate](../../src/Uniform2754CompleteQuotientDensity.lean) normalized by w. [tariff](../../src/Uniform2754ChainRepairWindow.lean) and [returned](../../src/Uniform2754ChainRepairReturn.lean) give the second. The distant discount cannot apply at 32 since 27+13>32. No multiplicity of prefixes within the trace is required for this charge.

Use the [ordinary departure at 26](ThreeGridRowZero.md), an inserted center, the usual fixed near preimage and [idle additional labels](ThreeGridIdle.md). Require all three senders as alternatives up to 17, a free visit at 18, then just the ordinary sender through 25 and a free visit at 26. At 27 all original labels miss. The exact rank share is about 1.263910812e−6. Count only direct words, no returns, shifting B to the next A. For K=1,A=0,B=4 the continuation including 4! is about 1.185069116e−9. Multiply by the target share, the two marked fees above, the near floor, the inserted and ordinary factors 1/N each, idle factors, the grant 4N, the ordered choice (q)₄ and the usual weight and unit cap. This gives 7,634.813698 μG against a booking of 2.152752 μG. The earlier lower bounds do not give upper estimates for these charges.

## Local repair on paper

Rebuild the marked credit **after** fixing the trace. Retain the actual generation a separately from the charged grade m. In [archived](../../src/Uniform2754ChainThreeMarked.lean) these can differ for an extra. With d the marker date let h=d+1+a and S the support of the restricted guide. Use

    marked u (exactRate h S * 2^46)

in place of the original marked account. Keep the same Visit u, support, rate and hot flag. This may be implemented as a specialized restricted archived guide, with the same filter as Guide.restrict. Its ready proof is as follows.

1. All seeds in S have the same site at h by the original landing and marker condition. By [rateBound](../../src/Uniform2754ChainThreeTight.lean), nonnegativity and sparseOfBound at h, S is Sparse at this mass.
2. For any U⊆S use sparseMono. The original grade and kept proofs still hold on U by inclusion. Apply [saved](../../src/Uniform2754ChainThreeMarked.lean) with this restricted sparsity proof, retaining the actual a, to obtain Stored. The date, state and hot conditions are unchanged. For the empty pool the existing resize rule still applies.
3. Apply this construction to far, middle and any marked extra. Use the same new account in the guide consumed by the book and in feeAt. Its inputs depend only on the target head, owner, shape, atom and trace. The proof of invariance under the last two target turns uses the old support equality. Enlarging a trace to the whole marker support again would lose the improvement.

This changes the priced book, so it needs the corresponding projected-price comparison with that book. The old numerical expression does not become cheaper by equality.

## Delayed ordinary reuse

For an ordinary cold trace with a sibling visit at date v−1 and v≤b, all seeds have the same site at v, at distance one. [Released](../../src/Alias29ContactsDemand.lean) holds with bound two. By the same exactRate argument at v the four fields of [Depart](../../src/Uniform2754ChainRepairDepart.lean) hold, giving a valid [gone](../../src/Uniform2754ChainRepairCredit.lean) account at the cut with mass exactRate v S times 2^46. In particular take v=27 in this witness. Any active lane costs at most this mass divided by 512 by [again](../../src/Uniform2754ChainRepairRate.lean). Idle still uses cardinality. The same proof works for any fixed site of nonzero distance at most two at v.

For the modified dormant image of [the proposed Opening](ThreeGridOpening.md) at b=t=28 the common image site is the sibling. Use gone at b on that image. The image injection and physical comparison are still required. The changed account needs no change to the set of lanes or to the backward honesty theorem. These are local price reductions. They leave a separate upper-bound computation for the resulting book.
