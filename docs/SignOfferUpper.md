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
