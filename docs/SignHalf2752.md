# Shared half decoder in the 2,752-byte signer

[`SignHalfUpper2752.lean`](../src/SignHalfUpper2752.lean) checks the 15
instructions from `0x20b0` through the JALR at `0x20e8`.
`Alias29.U2752.Signer.HalfUpper.run` gives exact instruction and cycle
counts. `HalfUpper.decode` exposes the result with a cost bound for the
offer callback. [`SignHalf2752.lean`](../src/SignHalf2752.lean) specializes
the proof to the existing HT0 interface `HalfDecode.run` and
`HalfDecode.decode`.

## Call and return

The decoder uses the ordinary suffix counts for the selected table.
The caller supplies each doubleword at `base + 512 + 8192*k + 8*j`
for rows 0 through 11 and columns 0 through the stated limit.
Its value must equal [`Rank.ways`](../src/Uniform2752RankCount.lean) for
a length-k word of sum j with all digits of the ordinary width.

| Layers | Base | Ordinary width | Column limit | Maximum half length |
| --- | --- | --- | --- | --- |
| HT1 and HT3 | `0x10000` | 43 | 397 | 11 |
| HT0 and HT2 | `0x28000` | 54 | 435 | 11 |

For a half of length `1 ≤ n ≤ 11` the sum cannot exceed the column
limit. Register x11 points to row n and the specified sum. Register
x10 holds a rank below both `2^64` and the number of words with the
specified digit widths, length and sum. In the HT0 specialization
the rank fits automatically by the table premise.

The first digit may have a different width. For the HT3 left half
the caller uses width 42 for this digit and width 43 for the rest.
The first iteration subtracts one row stride before reading a count,
so only ordinary rows are used inside the decoder. The separate
narrow count affects the caller's rank split and validity proof.

The caller supplies `n` in x14 and an aligned output pointer in x13.
The output fits inside `[0x42000, 0x420b0)`, with the HT0 specialization
retaining its smaller upper bound of `0x420a8`. The call preserves x1,
x2, x9, x19 and x31 and returns to the even address in x1. It advances
x13 by `8*n`, clears x14 and writes one doubleword per digit, in order,
leaving all other memory unchanged.

## Digit order and cost

On the suffix row, the loop starts at the current sum and scans toward
smaller sums. Each rejected block consumes five instructions. The
invariant keeps the remaining rank inside the remaining blocks, so
the scan stops before the column would underflow. A selected digit
`d` costs `10 + 5*d` instructions and leaves the suffix sum smaller
by `d`. The empty suffix has sum zero. Initialization and return each
cost one instruction, giving `10*n + 5*sum + 2` cycles in all.

The returned words agree directly with
[`Rank.half`](../src/Uniform2752Unrank.lean). The caller remains
responsible for the count table, splitting the rank into valid halves,
and providing the stated register and address facts.
