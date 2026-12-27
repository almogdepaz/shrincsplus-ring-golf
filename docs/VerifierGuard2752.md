# Verifier guard chain through PC 7040

[VerifierGuard2752](../src/VerifierGuard2752.lean) continues the
[forward pass and first call](VerifierForward2752.md). The theorems
are in `Alias29.U2752.Verifier.Unary`.

* `from_reply` starts at PC 6996 with the first answer already written.
  It takes the earlier `Forward.Guard` and `Forward.Call` states.
  `packet_words` recovers all eight packet words from that call's query.
* `guard` starts at PC 6928 and includes every guard call.
* `from_ring` includes the 46 forward records starting at PC 6496.

All three results take a fixed HASH function and require the byte
at 5166 in the initial ring state to have value `d ≤ 22`. The lemma
`valid_digit` gives this bound from `RingDigits.AtUnpack` when the word
at 5160 survives unpacking. No other data condition is needed at PC 6496.

## Per-call costs

[Front.prepare](../src/VerifierUnaryPacket.lean) decrements x28 by 256
and checks for equality with x24. It builds the request from the header,
serial and three node limbs. Only the equality case sets x3 to 135.

| From PC | To PC | Instructions | Cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| 6928 | 6992 | 15 or 16 | 15 or 16 | 0 |
| 6992 | 6996 | 1 | 130 | 1 |
| 6996 | 6928 or 7040 | 11 | 14 | 0 |

[consume](../src/VerifierUnaryReply.lean) keeps the low 121 answer
bits and appends the next digit, computed from the third answer word
modulo x3. The code resets x3 to 131 and branches back exactly when
x29 is below x28. These 11 instructions preserve all memory.

The full guard makes `n = d + 13` calls. Let `e` be 1 for digit 22
and 0 otherwise. From 6928 to 7040 the cost is `27*n + e` instructions
and `159*n + e` cycles. From the first reply it is
`11 + 27*(n-1)` instructions, `14 + 159*(n-1)` cycles and `n-1` blocks.
From PC 6496 add the forward pass of 918–1,010 instructions and cycles
to the full guard cost. `Run.execute` gives the exact charge for every
continuation fuel. `Run.segment` separately records the block count and
ordinary cycles for `FixedSegment`.

## Handoff to the sibling

[Front.loop](../src/VerifierUnaryLoop.lean) works with any initial
counter whose serial fits in a word. [Front.below](../src/VerifierGuardLanes.lean)
uses only radix 131 if the incoming serial is at most x24 and fits.
The guard satisfies this after its first call. Its result is the
decoded `Forward.firstQuery` answer followed by `d + 12` ordinary calls.

At PC 7040, `Done` places this result in x13–x15 and gives x28 = x29,
the base serial. `Keep` preserves the header, padding, ports, row
pointer x8, index x9, sibling pointer x19 and nonce x30. `saved`
retains all 46 forward records. `outside` covers the rest of memory
except the packet and reply buffers. Loading the sibling belongs to
the next segment.
