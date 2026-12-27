# The HT3 opening at the call to HT2

[SignHT3OpenPath](../src/SignHT3OpenPath.lean) connects
[open3](../src/Uniform2752VisitHT3Open.lean) to the
[signer's HT3 walk](SignerHT3Path.md). The namespace is
`Alias29.U2752.Signer.Scan.HT3.Opening`.

## Starting state

`execute` starts at PC `0x1b48`, with x2 equal to `0x18d0` and
`Stores.Decoded` for the chosen place. It takes three memory premises.

* [Copied](../src/SignHT3HeapRoute.lean) places the two subtrees from
  `OpenScan.chosen` at heap indices 2 and 3. The recursive predicate
  checks the two label limbs at each entry and the label bound
  `131 * 2^120`. At internal indices 2 through 411, the two 32-bit
  child pointers must name entries `2*i` and `2*i+1`. At tips 412
  through 823, the low 32 bits of the same word hold the leaf nonce,
  which is below five. `Copied.children` derives the machine walk's
  pointer predicate.
* [TopTokens.Stored](../src/SignTopTokens.lean) supplies the tokens
  and quotients for the selected pair. `Copied.pair` identifies
  `TopTokens.pair` at the saved heap with `OpenScan.pair`.
* [PathData.Table](SignerPathTables.md) supplies the path moduli.
  Its `loaded` and `transfer` lemmas can establish this premise from
  the initial image and preservation of the corresponding words.

These premises concern the input to the walk. The producer of the
copied heap, preservation of the saved words up to this PC and the
HT2 search itself remain separate obligations.

## Chosen path and fields

[Copied.opened](../src/SignHT3OpenValues.lean) supplies a successful
`open3` result. `Placed.path` follows the top-first binary route down
the tree and proves that sibling `j` in the resulting list is the
label at the signer's `sibling r j`. The list runs from the leaf
sibling upwards. Rows 0–311 have eight siblings and rows 312–411 have
seven. Rows below 256 use the right root as the opposite child and
all other rows use the left. The leaf index and marks come from the
retained top. `AtHT2.cached_leaf` proves the selected row is present
with all 22 chain lengths for any successful ideal cache run.

`execute` reaches PC `0x4d18` in at most 5,523 instructions and 5,634
cycles, with no HASH. It preserves the original `Output` and
`PathFrame` and gives an execution equality for arbitrary trailing
fuel. At that PC x11 holds the leaf index. Let `x` be the first
sibling's natural value, whose presence follows from `Linked.head`.

| Destination | Proven value |
|---|---|
| Field 137 | Selected leaf nonce |
| Field 139 | `Top.quotient` of the opposite root |
| Field 143 | `x / 55304` |
| Target at `0x18f0` | `x % 55304` |
| Path slots from 35 downwards | `Wire.pathField` of each remaining sibling, last sibling first |

`AtHT2.fixed` proves the field bounds and reconstructs the first
sibling from the quotient and target. `AtHT2.match_iff` reduces the
layer-three offer test to its cutoff and the required remainder
assuming preservation of the target word up to the callback.
