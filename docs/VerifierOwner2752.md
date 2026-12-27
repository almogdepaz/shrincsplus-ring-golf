# Owner-root call and first path entry

[OwnerRoot.execute](../src/VerifierOwnerPath.lean) runs the existing
[2,752-byte verifier](VerifierImage2752.md) from PC 7260 to PC 7464.
Only the entry PC is required. [fromLast](../src/VerifierOwner2752.lean)
also starts at PC 7040 under the [row-zero sibling](VerifierRow2752.md)
pointer and HASH port conditions. It completes the sibling calls and
uses the two labels in the order selected by the row.

| From PC | To PC | Instructions | Ordinary cycles | HASH blocks | Total cycles |
| --- | --- | ---: | ---: | ---: | ---: |
| 7260 | 7376 | 29 | 29 | 0 | 29 |
| 7376 | 7380 | 1 | 0 | 1 | 130 |
| 7380 | 7420 | 10 | 13 | 0 | 13 |
| 7420 | 7464 | 11 | 11 | 0 | 11 |
| 7260 | 7464 | 51 | 53 | 1 | 183 |

## Request and reply

[prepare](../src/VerifierOwnerPacket.lean) reads the position at 4320
and owner index at 4368. Registers x13–x15 supply the left label and
x16–x18 the right. [Request.typed](../src/VerifierOwnerPayload.lean)
specializes the actual query to a [Root](../src/Uniform2754CallsAddress.lean)
with a 48-bit position, a six-bit owner and two 129-bit labels.

* Word 0 has kind 5 at bit 8 and the top label bits at 40 and 41.
  The nonce is zero. The quarter nonce in x30 has no effect.
* Word 1 holds the position plus the owner shifted by 48 bits.
* Words 2–5 hold the low 128 bits of each label, left first.
* Words 6 and 7 are zero.

[root](../src/VerifierOwnerReply.lean) reaches PC 7420 in 40
instructions and 172 cycles. The parent in x11 and x10 is the low
120 bits of the answer plus the third answer word modulo 131
shifted by 120. The proof gives a fixed-hash segment and an exact
continuation equality for arbitrary remaining fuel.

## First path reader

At PC 7464 the parent is in x21 and x20. Its value is below
`131 * 2^120`. Register x22 holds the owner index, x24 points to the
first path slot at `0x5000`, x25 holds the height minus one, x26 is
`6 * 2^8`, x27 holds the position and x28 is zero. All memory outside
`[4096,4192)` survives. `Ready.records` preserves the field value
and modulus in each of the 36 unpacked path slots.

[Route.of_unpack](../src/VerifierOwnerRoute.lean) recovers the metadata
at the [unpack entry](VerifierRing2752.md). `Route.keep` transports it
through memory agreement on `[4320,4400)`. For profile `k`,
`Ready.route` gives the path limit `3 + k % 2 + k / 2` and preserves
the route and profile words. Execution of the path loop is separate.
