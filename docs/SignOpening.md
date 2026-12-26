# Owner opening and the call to the packer

[SignOpening](../src/SignOpening.lean) proves
`Alias29.U2752.Signer.Scan.Reveal.Opening.run` for the 2,752-byte
signer. From `opening` at `0x73b4` the accepted path reaches packer
entry at `0x621c` in 381 ordinary instructions and 444 cycles, including
the call. It performs no HASH. At entry, x1 holds the return PC
`0x74ac`, x2 holds `0x18d0` and x10 holds the original profile word
from `0x1900`.

| Part | Start PC | End PC | Instructions | Cycles |
|---|---|---|---:|---:|
| Check x22 against field 144 | `0x73b4` | `0x73c4` | 3 | 3 |
| Select the half and copy its sibling | `0x73c4` | `0x7400` | 15 | 15 |
| Select the quarter and copy its sibling | `0x7400` | `0x743c` | 15 | 15 |
| Write the selected nonce | `0x743c` | `0x744c` | 4 | 4 |
| Reveal layer 0 and call the packer | `0x744c` | `0x621c` | 344 | 407 |

[SignOpeningCode](../src/SignOpeningCode.lean) checks both selector
bytes, the four 32-bit link reads, the six sibling words and the nonce.
Byte `0x1444` selects a half link at tip offset 16 or 20. Byte
`0x144c` selects a quarter link at half offset 48 or 52. Each step
copies the opposite record's words at offsets 24, 32 and 40.
The quarter's 32-bit nonce at offset 48 is zero-extended.

[SignRevealZero](../src/SignRevealZero.lean) checks all 21 chains of
width 54, using the same loop body as layer 2 at a different PC. For
each digit, the proof copies the mark at chain index `53 - digit`
from the bank at `0x800000`. See [the other reveals](SignReveal.md)
for the common iteration proof.

`PackedInput` relates all these values to memory at the original
opening PC. Only fields 2 and 3, the first doubleword of field 138,
and fields 48 through 68 can change. `PackedInput.keeps` and
`Frame.saved` give the retry frame.

The caller supplies x22 equal to `0x70d80`, x2 equal to `0x18d0`,
two selector bytes each equal to zero or one, and digits below 54 in
21 consecutive doublewords at `0x42000`. The tip in x17, both halves
and the two quarters under the selected half must be eight-byte aligned
and have 56 bytes available from their address within
`[0x80000, 0x1000000)`. The owner path and menu construction still
need to supply those facts and identify the records. With a different
x22, `Opening.mismatch` reaches the rejection code at `0x136c` in
four instructions and four cycles with unchanged memory. The packer
body and its return are separate paths.
