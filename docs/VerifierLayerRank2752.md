# From a verifier draw to decoded digits

[VerifierLayerRank2752](../src/VerifierLayerRank2752.lean) follows an
accepted [WOTS draw](VerifierLayerDraw2752.md) through the 73-word
[split decoder](../src/SplitDecoder.lean) in the 2,752-byte verifier image.
The theorems live in `Alias29.U2752.Verifier.LayerDraw`.

## Entry points

* `startDecoded` starts HT0 at PC 8176. `Entry.decode` starts any layer
  at PC 8188 with x23 equal to the layer and x4 pointing at its row.
  Both assume the ordered incoming pair, the four preserved control rows,
  a leaf below 4096, and the loaded rank tables. The loader supplies these
  tables via [`Verifier.tables`](../src/VerifierImage2752.lean).
* The acceptance condition is `Draw.decode l.val x = some v`, where `x`
  consists of the low 144 bits of the actual HASH answer. Rejected draws
  take the [failure branch](../src/VerifierLayerDraw2752.lean).
* [`Gate.split`](../src/VerifierLayerDecoder.lean) uses the accepted
  branch at PC 8420. It proves the code placement and supplies the rank
  limbs, layer index and preserved bank to `SplitDecoder.run`. The run
  ends at PC 8712, the first load of the sibling check.

## Handoff

`Decoded` retains x23, x4, x26, x27 and x29 as the layer, row pointer,
leaf, tree and quotient. The saved path pointer remains at 4400. The
decoder writes only the 21 or 22 digit words at `0x4000`. From the original
draw entry the other possible writes are the packet and answer at
`[4096,4192)` and the word at 4400. Both the control rows and the rank
bank remain loaded for subsequent layers.

[`Decoded.word`](../src/VerifierLayerDigits.lean) gives each digit as a
64-bit load. `Decoded.valid` checks validity and recovers the accepted
rank from memory. `Decoded.lastNine` supplies the nine coverage inputs.
`Decoded.carry` identifies the remainder of x29 by the modulus at x4
plus 32 with the accepted carry. This describes the operands and result
of the upcoming REMU. Execution of the sibling and coverage checks is
outside this segment.

## Charges

For arbitrary remaining fuel, the combined execution adds one compression
and the exact `rankCycles` for the chosen layer and draw. The fuel increment
`rankInstructions` is at most that cycle count. `Decoded.bound` and
`allowances` give the following upper bounds from PC 8188.

| Layer | Cycles through decoder |
| --- | ---: |
| HT0 | 12,124 |
| HT1 | 11,164 |
| HT2 | 12,099 |
| HT3 | 11,189 |

The four bounds plus the three HT0 setup cycles sum to 46,579. This sum
covers only the four draw and decoder segments.
