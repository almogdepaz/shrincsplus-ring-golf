# HT0 half decoder in the 2752-byte signer

[`SignHalf2752.lean`](../src/SignHalf2752.lean) checks the 15 instructions at
`0x20b0` through the JALR at `0x20e8` in the submitted signer.
`Alias29.U2752.Signer.HalfDecode.run` gives both the exact instruction
count and the exact cycle count. The theorem `decode` exposes the same
result with a cost bound for the offer callback.

## Call and return

For a half of length `1 ≤ n ≤ 11` the sum is at most 435. The rank in
x10 must be below the number of width-54 words of length `n` with that
sum. Register x11 points to the corresponding count. The table
precondition is explicit for every row 0 through 11 and column 0 through
435. Each doubleword at `0x28200 + 8192*k + 8*j` must hold
[`Rank.ways`](../src/Uniform2752RankCount.lean) for that row and column.

The caller supplies `n` in x14 and an aligned output pointer in x13.
The output fits inside `[0x42000, 0x420a8)`. The call preserves x1, x2,
x9, x19 and x31 and returns to the even address in x1. It advances x13
by `8*n`, clears x14 and writes one doubleword per digit, in order,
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
