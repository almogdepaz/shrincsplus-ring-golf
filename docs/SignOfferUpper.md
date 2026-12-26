# HT1 to HT3 offer gates

`SignOfferUpperCode` defines the three upper signer levels and checks
the instruction slices beginning immediately after the offer HASH.
The namespace is `Alias29.U2752.Signer.OfferUpper`.

| Layer | First load | First split load | x8 left row | x9 right row |
| --- | --- | --- | --- | --- |
| HT1 | `0x2690` | `0x278c` | `0x26200` | `0x26e60` |
| HT2 | `0x2c58` | `0x2d54` | `0x3e200` | `0x3cf90` |
| HT3 | `0x31b4` | `0x32b0` | `0x27200` | `0x26e68` |

The reciprocal, modulus limbs, cutoff, carry modulus and row pointers
are image-specific constants. The three comparison branches share the
two-limb proof in `SignOfferZeroDraw`. The five correction instructions
and the two-instruction miss return are identical across levels.

## Gate behavior

`SignOfferUpperDraw` proves `divide` for the full 144-bit input range.
It uses `OfferZero.input` and `OfferZero.pair` for the three input words
and two residual limbs. The actual multiply instructions compute the
reference reciprocal estimate. The optional correction then gives the
exact quotient and rank. This takes at most 58 cycles.

`SignOfferUpper` proves `run` from the first load with x12 at `0x4040`
and x2 at `0x18d0`. All memory, x1 and x2 stay unchanged. The table
contents are unrestricted because the proof ends before the first split
load. `match_iff` relates the joint cutoff and carry decision to
`Uniform2752.CountScreen.Draw.decode` using the target at `0x18f0`.

* On a miss x10 is zero, x31 is unchanged and the signer returns via
  x1 with the low bit cleared. The bound is 73 cycles.
* On a hit x31 contains the caller's link from x1. The two pointers
  are as listed above and `OfferZero.pair` gives the exact rank below
  the corresponding census size. The bound is 76 cycles.

A path that fails the cutoff costs 12 cycles beyond its instruction
count. Paths that test the carry pay another three cycles for the
remainder instruction. All bounds exclude the preceding HASH.
