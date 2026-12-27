# First high digit in the 2,752-byte verifier

[FirstDivide.fromInput](../src/VerifierDivide2752.lean) runs the existing
image from the verification loader to PC 6004, the first instruction of
`extract`. Its only condition on the input and hash function is the
initial digest test `good (Locate.answer h input)`. The
[position proof](VerifierPosition2752.md) covers rejection at that test.
The theorem permits arbitrary remaining fuel.

## What reaches PC 6004

Write `x = input.2.2.toNat / 256^2549` for the high 203 signature bytes
and `q = x / 135`. These results hold even for malformed signature bytes.

* [AtExtract.digit](../src/VerifierDivideFirst.lean) gives `x % 135` in
  x17. For `Wire.pack sig`, [AtExtract.guard](../src/VerifierDivide2752.lean)
  identifies this digit as `sig.guard.val / 2^121`. The salt occupies
  the first 92 low bits and has high radix one.
* `AtExtract.limbs` identifies all 51 physical words at 0x6000 with the
  base-2³² limbs of `q`, stored least significant first. The list
  `memLimbs` reads them most significant first. x31 stays at 0x6000.
  x11 points to the last active word. The code drops at most one word,
  even if the quotient is zero.
* x15 holds 135, x16 holds 0x5ffc and x18 holds the original top
  quotient limb. x26 is zero exactly when `q = 0`. The divide changes
  only x11, x15, x16, x17, x18 and x26.
* x12 still points to the [first descriptor](../src/VerifierFirstDescriptor.lean)
  at 0xfe8b40. The loader places the words `[135, 92, 121, 0]` there.
  The first word supplies the divisor. The remaining three specify the
  low-bit offset, width and sibling modulus for the next block. x13 and
  x14 still bound the fixed-field output area `[0x2000, 0x31e0)`.
* `AtExtract.outside` preserves every byte outside `[0x6000, 0x60cc)`
  from the start of the copy, including the other half of the last
  doubleword. The typed inputs, ring digits and split decoder tables
  remain available. The final state agrees with the loader on every
  data word at or above the image data base.

## Exact cost

The [ring-digit proof](VerifierRing2752.md) ends at PC 5856. The
[copy and pointer setup](VerifierCopyHigh.md) cost 1,030 instructions
and cycles. [FirstDivide.first](../src/VerifierDivideFirst.lean)
then executes the divide at PC 5936. The prologue costs four
instructions and cycles. Each of the 51 iterations costs nine
instructions and 15 cycles because DIVU and REMU cost four cycles each.

| Quotient | Trim instructions | Divide instructions | Divide cycles | Active limbs | x11 |
| --- | ---: | ---: | ---: | ---: | --- |
| `q < 2^1600` | 4 | 467 | 773 | 50 | 0x60c4 |
| `q ≥ 2^1600` | 2 | 465 | 771 | 51 | 0x60c8 |

From the loader the totals are `1380 + k` instructions and
`1668 + k` cycles plus the divide row above, where `k` is the
position-dependent `Locate.count`. The sole HASH is the original
message query.

## Reusing the division proof

[FirstDivide.run](../src/VerifierDivideSpan.lean) applies at PC 5936
to an accessible divisor in `[1, 2^28]` and any active span of 1–51
limbs. Its `Active` invariant gives the two pointers, the numerical
value and zero words above the span. The result reestablishes `Active`
for the trimmed quotient. The [trim proof](../src/VerifierDivideTrim.lean)
also covers the three-instruction case when the single remaining word
is zero. The [loop proof](../src/VerifierDivideLoop.lean) relates the
timed steps to `DivideLoop.loop_run` by determinism at equal instruction
counts. [The arithmetic proof](../src/VerifierDivideValue.lean) connects
the memory updates and x26 to the integer quotient.

Execution stops before the low-strip loads. Combining and storing the
guard, advancing the field loop and verifying later fields remain open.
