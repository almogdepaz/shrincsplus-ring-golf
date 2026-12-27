# Descriptor tables and path selection in the 2,752-byte verifier

The verifier reads 143 fixed fields and 36 fields from one of four
path rows. The digest selects the row. The salt is read separately.
The proofs below are in `Alias29.U2752.Verifier.Descriptors` and use
the [existing image](VerifierImage2752.md).

## Words loaded by the contest loader

[initial](../src/VerifierDescriptorTables.lean) proves `Tables` for
arbitrary verification inputs and arbitrary companion images. It covers
all 287 descriptors in the [image data](../src/VerifierImageData.lean),
including the three rows that a particular execution skips.

| Table | First byte | Exclusive end | Records | Record index |
| --- | ---: | ---: | ---: | --- |
| Fixed | `0xfe8b40` | `0xfe9d20` | 143 | 0 through 142 |
| Paths | `0xfe9d20` | `0xfeaf20` | 4 × 36 | 0 through 35 in each row |

Each 32-byte record holds the high radix, low bit offset, low width
and sibling modulus, in that order. [word_read](../src/VerifierDescriptorRead.lean)
reconstructs each 64-bit word from the loader's little-endian bytes.
`Tables.field` identifies the words of `fixed (i+1)` at index `i`.
`Tables.path` identifies the four words starting at index `4*j` of
`pathRow k` at position `j` in row `k`.

[InTable.loads](../src/VerifierDescriptorBounds.lean) proves the four
machine loads are valid. Every divisor lies in `[1, 2^28]`, every width
is supported by [combine](VerifierCombine2752.md) and every low field
fits within the first 2,549 signature bytes. The fixed modulus is zero.
For a path field the start is `16648 + 104*j`, the width is 104 and the
modulus is `Wire.pathMod k j` in `[1, 512]`. The high radix is
`pathRadix` of that modulus.

## Execution

[Tables.keep](../src/VerifierDescriptors2752.lean) requires equal memory
only in the descriptor interval. `of_loader` accepts the preserved
image data from [FirstDivide.fromInput](VerifierDivide2752.md).
`Tables.divide` supplies the divisor and its bounds at PC 5936 for
any fixed index, given the descriptor pointer and active dividend.
It returns the timed division, unchanged pointer and both tables.
`Tables.after_combine` preserves the tables for output records ending
at or below `0x6000`.

[dispatch](../src/VerifierDescriptorDispatch.lean) executes the eight
instructions at PC 6192 in 11 cycles with no HASH. It reads the profile
at 4392 and adds `1152*k` to the descriptor pointer. At PC 6224 the
output range is `[0x5000, 0x5480)`. Memory is unchanged. Only x5, x6,
x12, x13 and x14 can change. Including the last fixed combine and its
fall-through, `last_fixed` takes 26 instructions and 29 cycles.

`Tables.enter_path` assumes the end of the fixed loop with the loaded
tables, the active quotient, x12 at the path table and the profile
saved by [RingDigits.AtUnpack](VerifierRing2752.md). It preserves that
quotient and supplies all four words of the first owner descriptor,
`[33536, 16648, 104, 256]`, at the selected address. Establishing the
fixed-loop exit from the loader and iterating the path loop remain
separate obligations.
