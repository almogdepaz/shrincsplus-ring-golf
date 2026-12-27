# Reconstructing one verifier field

[VerifierCombine2752](../src/VerifierCombine2752.lean) checks both copies
of [`combine`](../src/VerifierImageCode.lean) in the
[2,752-byte verifier](VerifierImage2752.md). The namespace is
`Alias29.U2752.Verifier.Combine`.

## Register and memory contract

[`run`](../src/VerifierCombineStore.lean) needs the 28 instruction words
at the current PC, a supported width `n` in x21 and an 8-byte-aligned,
in-bounds 32-byte record at x13. Interpret registers as unsigned integers.
The first three words of the record, least significant word first, encode

```
((x23 + 2^64 * x24) mod 2^n) + 2^n * x17
```

The incoming low pair may contain bits of the following field. The
[arithmetic](../src/VerifierCombineWords.lean) allows every 64-bit high
digit and includes any overflow into the third word. `Done.words` gives
the three individual readbacks. The fourth word receives x22, the sibling
modulus. The code advances the descriptor pointer x12 and the output
pointer x13 by 32 and the PC by 112. The only registers that can change
are x5–x7, x12–x13 and x23–x25. Every memory word outside the record is preserved. In the
two output windows, `Done.retain` preserves the verifier inputs, the
split decoder tables and all words from the high-strip buffer at
`0x6000` upwards.

## Instructions and costs

[The prefix proof](../src/VerifierCombineCode.lean) follows the branch
tests and jumps through the actual instruction slices. The following
totals include all four stores and both pointer increments.

| Width in x21 | Fields using the case | Ordinary steps and cycles |
|---|---|---:|
| 0 | Five nonces | 12 |
| 62 | Top sibling quotient | 16 |
| 65 through 127 | All other records, including 104-bit path slots | 17 |

`fixed_run` and `path_run` specialize the proof to a slot index, its
descriptor width and the loop's x13 and x14. They also prove one
additional step and cycle for the following BLTU. It changes only the PC.

| Fields | Combine PC | BLTU PC | Next division | Final fall-through |
|---|---:|---:|---:|---:|
| 1–143 at `0x2000` | 6076 | 6188 | 5936 | 6192 |
| 144–179 at `0x5000` | 6364 | 6476 | 6224 | 6480 |

`costs` sums the combine charges over the 143 fixed descriptors and
over each of the four possible 36-entry path rows. The sums are 2,405
and 612 respectively, excluding the BLTU instructions.

## Connection to the wire

`Done.descriptor_read` connects the stored integer to
[`Wire.descRead`](../src/Wire2752Read.lean) given the register values
from the preceding division and extraction. These are the width, the
high remainder and, for a nonzero width, the 128-bit window at the
descriptor's start bit. The final window may extend past the low strip.
Only the bits within the field contribute. For a packed `Wire.Sig2752`,
`Done.fixed_field` and `Done.path_field` identify the result with the
indexed entry of `Wire.fields`. The path theorem also identifies the
stored modulus given the descriptor's fourth word in x22.

The caller still has to establish those registers, the output slot
and the limit on entry. These local results leave the iteration of
the two loops and the final residual check open.

Build with `lake build +VerifierCombine2752`.
