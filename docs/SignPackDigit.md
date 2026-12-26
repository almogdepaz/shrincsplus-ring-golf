# Signer digit split and low-strip insertion

[SignPackDigit](../src/SignPackDigit.lean) checks the 2,752-byte
signer's path from `digit` at `0x68e4` to `horner` at `0x6998`, or
to `fail` at `0x68dc`. All PCs are in `Signer.image`. The theorems are
in `Alias29.U2752.Signer.PackDigit`.

The input is the 192-bit little-endian field at x3. `room` requires
an eight-byte-aligned address between `0x70000` and `0x710c8`
inclusive. The width `w` in x6 may be zero and must be below 128 and
different from 64. The four schedules in
[the pack generator](../generators/pack_image_2752.py) use widths
0, 62, 92, 100, 101, 104, 120 and 121. The one-word and two-word
cases use different shift formulas.

[SignPackSplit](../src/SignPackSplit.lean) checks each branch. By
[SignPackBits](../src/SignPackBits.lean), these checks succeed exactly
when the field is below `2^(64+w)`. For larger inputs `rejected`
reaches the failure handler without stores. Below width 64 it takes
8 instructions if the top word is nonzero and 10 if the middle word
fails. Above width 64 it takes 9.

On success `run` takes the incoming x4 equal to `p+w` for a bit
position `p ≤ 21032`. It reaches the Horner check with x4 equal to
`p`, x3 decreased by 24, and x14 equal to the field divided by
`2^w` rounded down. It preserves x1, x2, x5 through x10 and x31.

| Width | Split instructions | Insertion instructions |
|---|---:|---:|
| Zero | 12 | 0 |
| 1 to 63 | 18 | 13 if aligned, 20 otherwise |
| 65 to 127 | 14 | 13 if aligned, 20 otherwise |

The cycle counts equal the instruction counts. Alignment means
`p % 64 = 0`. [SignPackInsert](../src/SignPackInsert.lean) checks
the third store only on the unaligned route. `Output.bit` proves
for all 354 words through the end of the signature that the program
ORs precisely the field's low bits into positions `[p,p+w)`.
`Output.frame` gives unchanged memory outside the signature for
`640 ≤ p`. Using the OR as a replacement requires the bits at those
positions to have been cleared. The caller still supplies its schedule,
cursor and field bounds. The high radix check, Horner update, overflow
check and return are subsequent instructions.
