# HT0 offer after HASH

Module `SignOfferZero` proves `Alias29.U2752.Signer.OfferZero.run`,
which starts at signer PC `0x2134`.
The owner callback has just received its first HASH answer. The theorem
requires the answer pointer in x12 (`0x4040`), the state pointer in x2
(`0x18d0`), the count table in memory, and the `Half` contract below.

* `reply` connects the four stored answer words to `Draw.read`. Only the
  low 144 bits enter the draw. `divide` proves exact quotient and rank
  after the optional subtraction, even for answers above the cutoff.
* `gate` reaches the hit branch exactly on `Match`. The quotient must
  pass the strict cutoff and its residue modulo 54,398 must equal the
  target at `0x18f0`. `match_iff` gives the equivalent statement about
  `Uniform2752.CountScreen.Draw.decode`.
* A miss returns via x1 (clearing the low bit) with x10 zero, x2 and
  x1 unchanged, and all memory preserved. This takes at most 73 cycles.
* On a hit, `search` checks each candidate sum using the complete
  128-bit product of two 64-bit counts. It stops at the sum and
  residual rank selected by `Rank.seek`. The proof uses the existing
  census to bound the rank and covers empty rows. `splitDiv` checks
  both quotient and remainder through the restoring divider at `0x151c`.
* `calls` invokes the shared digit decoder twice. `digits_eq` connects the
  concatenated halves to `Uniform2752.CountScreen.unrank (layer 0)`.
  At `0x229c` the 21 words in `[0x42000,0x420a8)` are those exact
  digits. All other memory is unchanged. x31 holds the original link,
  x1 holds `0x229c`, x2 keeps the state pointer, x13 points past the
  last digit and x14 is zero.

The hit bound is `3147 + 20*j` ordinary cycles for selected left sum
`j ≤ 435`, hence at most 11,847. It includes 13 cycles for the final
row test, up to 20 for each skipped row, 658 for divider setup and
execution, and 2,398 for both digit calls and their setup. These bounds
exclude the prior HASH and the screen starting at `0x229c`.

## Dependencies

`Table` specifies `Rank.ways` for uniform width 54 at addresses
`0x28200 + 8192*k + 8*j`, for `k ≤ 11` and `j ≤ 435`.
The caller must establish the table. The local proof uses the signer
image directly for all code except the shared routine at `0x20b0`.
`SignOfferZeroRow` states its required behavior as a proposition.
It includes digit values, cost, return, register preservation and the
write range. In particular the first call must preserve the count table,
right pointer and saved remainder for the second call.
