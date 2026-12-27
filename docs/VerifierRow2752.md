# Sibling half of a verifier ring row

[RingSibling.execute](../src/VerifierRow2752.lean) starts at PC 7040
in the [2,752-byte verifier](VerifierImage2752.md), just after the
owner's unary calls for row `i`. It reaches the next pair at PC 6756
for rows 45 through 1 and the owner-root setup at PC 7260 for row 0.
No branch on this stretch rejects.

## Entry conditions

The theorem takes any fixed HASH answer function. It needs `i < 46`,
PC 7040 and the following state.

| Location | Value |
| --- | --- |
| x8 | Row address `5184 + 8*i` |
| x9 | `i` |
| x19 | Sibling address `8192 + 32*(i+1)` |
| x3, x5 | 131, 0 |
| x10, x11, x12 | 4096, 64, 4160 |
| Word at 4112 | 0 |

The owner in x13–x15, header at 4096, row and sibling words can have
any contents. In particular, the old serial and base in x28 and x29
play no role. [metadata](../src/VerifierRowFields.lean) reads the
sibling halfword, direction and digit from a [forward row](VerifierForward2752.md).
The guard occupies output slot 0. For the sibling in row `i`,
`result_of_record` uses [unpacked slot](VerifierCombine2752.md) `i+1`,
corresponding to wire field `i+2`.

## Execution and costs

[setup](../src/VerifierRowSetup.lean) saves the owner in x20–x22
and loads three sibling words into x13–x15. Write `C` for the
halfword at offset 2, `D` for byte 6 and `B` for byte 4 of the row.
The serial base is `i*2^26 + C*2^14 + 256`. A zero digit skips the
loop. Otherwise [walk](../src/VerifierRowWalk.lean) follows exactly
`D` calls, including when `D = 255`.

For `n` descending from `D-1` to 0, the [one-block request](../src/VerifierRowPacket.lean)
uses the header, serial `base + 256*n` and the low 129 bits of the
current sibling starting at bit 383. [The reply](../src/VerifierRowReply.lean)
contributes its low 121 bits and the third 64-bit word reduced modulo
131 above them. The serial reaches the base without wrapping. The
induction uses the answer to each actual request under the same
function throughout.

[order](../src/VerifierRowOrder.lean) puts the left label in x13–x15
and the right label in x16–x18. When `B = 0` the owner is on the
left. Any nonzero byte places it on the right. The code subtracts
8 from x8, 1 from x9 and 32 from x19. The signed comparison of x9
against zero selects the exit. `Next.pair` gives the exact pointers
for the preceding row whenever `i > 0`.

| Direction | Instructions | Ordinary cycles | Total cycles | HASH blocks |
| --- | ---: | ---: | ---: | ---: |
| `B = 0` | 30 + 25D | 30 + 27D | 30 + 157D | D |
| `B ≠ 0` | 24 + 25D | 24 + 27D | 24 + 157D | D |

`execute` gives both a `FixedSegment` and the exact continuation
equality for arbitrary remaining fuel. The header, padding, all words
outside `[4096,4192)`, the HASH ports, x3, x24 and the quarter nonce
in x30 survive. The next pair and owner-root code remain separate.
