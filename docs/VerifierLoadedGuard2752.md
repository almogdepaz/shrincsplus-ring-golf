# From verifier entry to the first ring sibling

[Unpack.to_sibling](../src/VerifierLoadedGuard2752.lean) runs the
2,752-byte verifier from its loader to PC 7040. It assumes a passing
message digest and a successful `Wire.unpack` in the selected profile.
The companion images and answer function are arbitrary. The two early
failure cases are covered by [Unpack.rejected](VerifierUnpack2752.md).

## Request and result

[RingEntry.forward](../src/VerifierLoadedWords.lean) supplies the
[forward pass](VerifierForwardPositions2752.md) from the same digest
as the unpacker. The route words and digit bytes survive both loops.
The caps come from the original image data.

For the final digit `d = Forward.value a 46`, the first guard request
uses row 45, the active column after the 46 route bits, and degree
`d + 12`. Its header uses the packed digest coordinates. `RingEntry.query`
uses the three words of the typed guard, including its possible high bit
at position 128. The first reduction uses radix 135 if `d = 22` and 131
otherwise. `RingEntry.result` identifies the final three words with
`guardResult`, whose remaining calls all use radix 131.

## Cost and handoff

| Segment | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| [Loader and unpack](VerifierUnpack2752.md) | 61,021 | 96,016 | 1 |
| [Forward rows](VerifierForward2752.md) | 1,010 | 1,010 | 0 |
| [Guard chain](VerifierGuard2752.md) | 946 | 5,566 | d + 13 |
| Total through PC 7040 | 62,977 | 102,592 | d + 14 |

Since `d ≤ 22`, the total is at most 36 blocks. The execution resumes
with any remaining fuel. `AtSibling` supplies the ordered row information
for all 46 slots, the row 45 cursor, sibling pointer, quarter nonce,
HASH ports and guard output. The x24 limit still uses the serial from
the same ring entry, so later rows can rule out the extra guard lane.
All 179 typed records, input bytes, decoder
tables and the image data remain available. The sibling calls and rest
of the verifier are separate obligations.
