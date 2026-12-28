# Generated direct schedules at 2,752

The [manifest](WarmModules2752.csv) lists 29 modules importing
WarmLaneKernel2752.lean on bramcohen/w9-warm-masks. It gives
the number of check declarations and slices, the slot counts
and SHA-256 of each generated source. The [generator](scripts/warm_modules_2752.py)
recreates them from the [lane schedule](WarmLanes2752.md).
From the repository root run

    python3 -I -B docs/reduction/scripts/warm_modules_2752.py

This reconstructs all 29 calibration sources in memory and
compares their hashes and dimensions with the manifest.
It needs no generated Lean files on disk. Use `--only 4`
to print the largest module by batch count.
The common kernel is hand-written. The 29 generated
modules plus the kernel occupy 512392 source bytes.

Each module exposes `evaluate (w : Words)`. The `check0` through
`check(batches−1)` declarations use **synthetic timing inputs**.
They check the arithmetic on the real dimensions and partition.
They do not prove a numerical upper bound for a load. The real
inputs, the proof of their correspondence and the final load
comparison remain separate. In particular the synthetic success
of a batch cannot be used as its cash receipt.

## Coordinates

A slice is identified by q,k,family,offset. The serial number
is a convenient unique index. In module k process all q from
max(12,k) to 28, adding shared slices once in module q. For a
shared slice the stored k=q is a routing tag. Its dual sums over
all admissible counts as in Warm lanes.

| Family | Front | Rear | s order |
|---|---|---|---|
| 0 | seven low even keys | 30 | 0 through min(k,3) |
| 1 | seven low even keys | 10 above load 12, else 30 | 4 through min(k,12) |
| 2 | high cardinalities 1…3 | 10, degree above 12 | k down to max(0,13−(q−k)) |
| 3 | high cardinalities 1…3, degree above 12 | 10, degree at most 12 | 0 through min(k,12) |
| 100+s | high cardinality 4 | 10, degree above 12 | fixed s |
| 200+s | high cardinality 4, degree above 12 | 10, degree at most 12 | fixed s |
| 300+s | six low odd keys | same convention as 0 and 1 | fixed s |

Use increasing first-key order, and lexicographic order on the
rear key pairs, including unused buckets as zero prices.
For 30 nominal keys take n=0 for ordinary v and n in
0,1,2,3,4,5,10,11 for v=4,8. For ten pooled keys use
(0,0)…(0,4) then (1,0)…(1,4). A rear lane varies the key
inside the s position. Offset counts rear lanes from zero in
the given order. Stride is the number of base-2^640 digits per
rear lane, with y fastest, then front index, then shifted p.
The slice has lanes·stride slots. The active list gives the
number of leading rear lanes present at each t starting at
firstT. It retains zeros to keep the alignment of t.

## Interface and proof boundaries

For nonzero active count m at t, left supplies the packed L_t
triangle and right the m active lanes of the t slice of B,
renumbered locally. Use the shifts and trimmed degrees of
Warm lanes. The product fits the allocated slice by the degree
bounds. The dual supplies the full price word in reverse order.
The middle digit of the dot is shifted left by restore, the
sum of the three rounding shifts. Restore before adding slices.
The [rounding argument](WarmRound2752.md) assumes the input
bounds and the exact price before rounding.

Take at most eight slices and 80 nonempty products per batch.
There are 614 batches, 4422 slices, 944631630 fee slots and
104496100 dot slots. The batch declarations are processed
sequentially. For an isolated probe import the module in the
manifest and print axioms for every check in index order.

In the calibration, `tile` constructs n copies of a digit by
halving n. Fuel 16 suffices because n≤32768. Each front is a
constant digit repeated stride times. Each rear has one
constant digit at the start of each active lane. Their product
therefore has stride·m copies of the scalar product. The
reversed price is constant throughout the slice. Summing the
scalar products with these multiplicities gives the independent
target. The generator checks that even the product of the two
coefficient sums in the dot is below 2^640. This workload
includes generation of the synthetic words, no real menu or
dual price generation, and no widening.
