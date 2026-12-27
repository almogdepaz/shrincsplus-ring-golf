# Verifier ring digits at PC 4728

[VerifierRing2752](../src/VerifierRing2752.lean) continues
[the position proof](VerifierPosition2752.md) on the existing 2,752-byte
image. `Alias29.U2752.Verifier.RingDigits.fromInput` covers arbitrary
loader inputs and a fixed hash function when the digest passes the
initial quotient test. The previous `Locate.rejected` covers a failed test.

## From the selected position to the unpacker

`ringDigits` takes 282 instructions and 396 cycles, with no HASH.
`AtUnpack.next` gives the code at PC 5856. The run has used one
compression in total. The totals below start at PC 4096.

| Position profile | Instructions | Cycles |
|---|---:|---:|
| 0 | 392 | 680 |
| 1 | 397 | 685 |
| 2 | 401 | 689 |
| 3 | 402 | 690 |

The typed input buffers, HASH output, mark, path profile and split
decoder tables are still available. `AtUnpack.keep` covers memory outside
the two half-open ranges `[4320,4384)` and `[5120,5168)`. The latter
range comprises six machine words for 47 bytes. `AtUnpack.regs` preserves
the register tuple specified by `Images.Fields.tracked`.

## What the stores mean

* `AtUnpack.header` gives the packed position at 4320 and its four
  components at 4328, 4336, 4344 and 4352. The route tail, low route
  bits and their count are at 4360, 4368 and 4376.
* [VerifierRingData](../src/VerifierRingData.lean) reads the five packed
  alphabets and the divisor `255^6` from this image. The proof checks
  each of the twelve indexed LHU instructions, including the displacement
  of 510 bytes for the second group.
* [VerifierRingLayout](../src/VerifierRingLayout.lean) reuses the public
  alphabet decoder. The current cutoff 432,605,499 lies below the older
  cutoff 432,608,196. On this domain the two rank projections and the two
  route projections agree by definition. The rectangle uses the current
  layout and its own quotient by 75,723.
* [AtUnpack.byte](../src/VerifierRing2752.lean) identifies every byte
  at `5120 + j`, for `j < 47`, with the selected alphabet digit.
  Bytes 0 through 45 use four-bit digits. Byte 46 uses the guard
  halfword divided by 256, which can reach 22 and needs five bits.

The proof ends before the first instruction of `unpack`. The signature
strips, ring traversal and later verifier stages remain to be executed.
