# Verifier pair call on rows 44 through 0

[RingPair.Entry.execute](../src/VerifierRingPair2752.lean) follows the
2,752-byte verifier from PC 6756 to PC 6928. The namespace is
`Alias29.U2752.Verifier.RingPair`.

[Entry](../src/VerifierRingPairStart.lean) takes row `i < 45`, x8 at
the [saved word](VerifierForward2752.md) `5184 + 8*i`, x9 equal to
`i`, x3 equal to 131, and x5, x10, x11 and x12 equal to 0, 4096, 64
and 4160 respectively. The padding word at 4112 must be zero. The code
uses the ordered child triples in x13–x15 and x16–x18, the header at
4096 and the current nonce register x30. It leaves x19 unchanged.

## Request and answer

The [serial](../src/VerifierRingPairSerial.lean) uses the first
halfword of the saved row as column and byte 5 as cap. `saved_fields`
links those fields to the forward pass. The base in x29 is
`i*2^26 + column*2^14 + 256`. The current value in x28 is the base
plus `256*cap`. On row 1 only, the packet copy in x7 also takes x30
by bitwise OR. Given x30 loaded by the forward pass, `nonce_serial`
identifies the upper half with the low 32 bits of the quarter nonce.

[Entry.prepare](../src/VerifierRingPairPacket.lean) checks all eight
request words and the one-block HASH at 6888. `Call.reply` uses the
low 121 answer bits and the third answer word modulo 131 to produce
the next triple in x13–x15. The packet and all four reply words remain
in memory at 6928. Only the packet and reply buffers can change.

| From PC | To PC | Instructions | Cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| 6756 | 6804 | 11 or 12 | 11 or 12 | 0 |
| 6804 | 6888 | 21 | 21 | 0 |
| 6888 | 6892 | 1 | 130 | 1 |
| 6892 | 6928 | 9 | 12 | 0 |

`Done.execute` gives 42 instructions and 174 cycles, plus one of each
on row 1, for any fixed HASH function and continuation fuel.
`Done.segment` gives one block and 44 ordinary cycles, 45 on row 1.

`Reply.ready` uses a positive cap to identify the continuing unary
entry. `Reply.below` places its serial below the preserved guard limit
in x24 if the saved column is below 2,049 and the limit came from the
guard. These are conditions for the following loop. The pair proof
itself works for any saved word and does not execute that loop.
