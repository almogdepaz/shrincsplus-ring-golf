# Verifier WOTS draw for 2,752-byte signatures

[VerifierLayerDraw2752](../src/VerifierLayerDraw2752.lean) checks the
[verifier image](VerifierImage2752.md) from HT0 setup through the quotient
test. The theorems live in `Alias29.U2752.Verifier.LayerDraw`.

## Entry and packet

* `start` begins at PC 8176. It needs the ordered pair of 128-bit nodes
  in x12/x13 and x15/x16, the four control rows in memory and a leaf index
  below 4096. The first three instructions set x23 to zero and x4 to
  `0xfe8700`.
* [`Entry.gate`](../src/VerifierLayerGate.lean) begins at PC 8188 for any
  layer `l < 4`. It expects the same node and memory conditions, x23 equal
  to the layer and x4 pointing at row `0xfe8700 + 272*l`.
  [`initial`](../src/VerifierLayerRows.lean) reads all four rows from the
  loader. `Rows.keep` carries them through earlier code that preserves
  the words up to the descriptor area.
* [`addresses`](../src/VerifierLayerWire.lean) derives the tree and leaf
  from the digest positions when the words at 4320 through 4352 survive
  from the unpacker entry. The tree is the packed position shifted right
  by 9, 19, 28 or 37 bits. The leaf is the word at `4328 + 8*l`.
* [`Entry.atHash`](../src/VerifierLayerPacket.lean) identifies the actual
  HASH at PC 8280, including all eight words read from 4096.
  `Input.wire` equates its one-block query to `wireHWots` with counter
  zero and both 129th node bits clear.

## Result and charges

[`Entry.receive`](../src/VerifierLayerReply.lean) reaches PC 8296 with
the answer at 4160 and the modulus and multiplier loaded into x13/x14
and x30. This takes 27 instructions and 156 cycles from PC 8188.
`Entry.divide` applies [DrawArithmetic](../src/DrawArithmetic.lean)
to that state. For any hash function and any remaining fuel, the
[gate](../src/VerifierLayerGate.lean) charges one compression and one
of the following pairs through the branch at PC 8404.

| Instructions from 8188 | Cycles |
| ---: | ---: |
| 48 | 189 |
| 50 | 191 |
| 54 | 195 |
| 55 | 196 |

The HT0 setup adds three instructions and three cycles. For the low
144 bits `x` of the answer, x29 contains the quotient by `newNX l` and
x6 and x5 hold the high and low words of the remainder. The draw leaves
x23 and x4 at the current layer and row, x26 and x27 at the leaf and
tree, and the original x24 saved at 4400. All memory outside
`[4096,4192)` and the word at 4400 is preserved. `Frame.rows` and
`Frame.tables` carry the control rows and loaded decoder bank forward.

* Below `cutoff l`, execution reaches PC 8420. `Gate.rank` gives the
  in-range 112-bit rank and the register equalities for
  [SplitDecoder.run](../src/SplitDecoder.lean).
* At or above the cutoff, execution reaches PC 8408. `Entry.halt` proves
  that the failed decode takes three further instructions and cycles,
  halting at PC 8416 with status 1 and no further compression.

Deriving the ordered pair from the incoming path and executing the split
decoder and later layer code are separate obligations.
