# High-strip copy in the 2,752-byte verifier

The [verifier image](../src/VerifierImage2752.lean) enters
[unpack](../src/VerifierImageCode.lean) at PC 5856. The signature
occupies bytes 80 through 2831. Its last 203 bytes hold the high
digits, starting at byte 2629.

## Copy and padding

[CopyHigh.run](../src/VerifierCopyHigh.lean) needs only the entry PC.
It works even when the destination initially contains nonzero data.

| Instructions executed | Steps and cycles | Next PC |
| --- | ---: | ---: |
| Set source, destination, stop and limb pointers | 8 | 5888 |
| Load, store, advance both pointers and branch, 203 times | 1,015 | 5908 |
| Store a zero byte at 0x60cb | 1 | 5912 |
| Set descriptor, output and output-limit pointers | 6 | 5936 |

The copy alone costs 1,024 cycles. The loop copies the input bytes in
order into `0x6000` through `0x60ca`. Every byte outside the 204-byte
destination survives, including the other four bytes of its last
doubleword. Only x5, x6, x7, x8, x11 and x31 can change during the copy.
The final x31 and x11 identify the low and high 32-bit limbs.

## Dividend at the first descriptor

[Copied.limb and Copied.limbs](../src/VerifierCopyLimbs.lean) read the
51 limbs with the machine's 32-bit loads. The top limb has 24 signature
bits and eight zero bits. [memLimbs](../src/DivideMem.lean) lists the
limbs most significant first, giving exactly
`limbsBE (2^32) 51 (sig.toNat / 256^2549)` from
[UnpackSpec](../src/UnpackSpec.lean). This holds for arbitrary supplied
signature bytes. [Copied.value](../src/VerifierCopyLimbs.lean) recovers
the high integer without truncation.

[CopyHigh.execute](../src/VerifierCopyEntry.lean) assumes the entry PC
and the typed verifier inputs in memory. Including the three pointer
initializers, the run takes 1,030 instructions and cycles with zero
HASH calls. It preserves those inputs, carries the 51 limbs into the
first division and places x12 at the original descriptor table. The
output interval is `[0x2000, 0x31e0)` for the 143 fixed fields.
`AtDivision.next` supplies the code at PC 5936 and a readable,
unchanged first descriptor word. The caller must establish the entry
state. Executing the divisions and recovering all fields remain separate.
