# Leaf HASH in the 2,752-byte verifier

[VerifierLeaf2752](../src/VerifierLeaf2752.lean) checks the
[image's leaf instructions](../src/VerifierImageChains.lean) from PC
10772 to the tree entry at 11008. The namespace is
`Alias29.U2752.Verifier.Leaf`. `Entry.sim` gives the exact oracle
simulation. `Entry.eval` evaluates the same requests for any fixed HASH
function and any remaining instruction budget. `Entry.segment` bounds
every possible reply.

## Entry and requests

[`Entry s u l xs`](../src/VerifierLeafCode.lean) uses the layer address
from state `s` and the saved endpoints in state `u` at the end of the
chains. For a layer with `n = plain + 9` endpoints, x25 holds `n`, x20
points at endpoint `n - 3`, and [`PairWrite.Bank`](../src/PairWriteCode.lean)
supplies the words and high bits. The x24 mask must be below `2^n`.
The shift reads all remaining bits, so the bank's prefix guarantee
alone would leave extra bits in the header. Entry also supplies the
layer in x1, control row pointer in x4, leaf below 4096 in x26, tree
in x27 and loaded rows.

* [`Entry.head`](../src/VerifierLeafMask.lean) reads the step field from
  [`FixedWire.Fields.nonce`](VerifierWireFixed2752.md) at
  `0x30a0 + 32*l`. The three endpoint high bits occupy bits 40 to 42.
  [`Entry.block`](../src/VerifierLeafLoad.lean) supplies the six endpoint
  words in order. At PC 10908 the query is `wireCircuit` of kind 1.
* [`Ready.path`](../src/VerifierLeafDispatch.lean) follows the layer test.
  On HT1 and HT2 the second HASH at PC 10960 uses
  [`wireRep 1`](../src/VerifierLeafPacket.lean), producing kind 9. The edit clears
  the high mask and preserves the layer, tree, leaf and nonce. The
  payload contains the entire first answer followed by two zero words.

## Exit and charges

[`Done.value`](../src/VerifierLeafReduce.lean) identifies x20 and x21
with [`LeafAnswer.value`](../src/HypertreeLeafAnswer.lean) of the last
reply. The low `w` bits come directly from that reply. Its third
64-bit word modulo 131 contributes the digit at weight `2^w`.

| Layers | w | Instructions | Ordinary cycles | HASH blocks | Total cycles |
| --- | ---: | ---: | ---: | ---: | ---: |
| HT0, HT3 | 120 | 50 | 52 | 1 | 182 |
| HT1, HT2 | 119 | 59 | 60 | 2 | 320 |

At PC 11008 x23 holds the restored layer, x4 still points to its row
and x26 and x27 still hold the leaf and tree. Memory outside
`[4096,4160)` survives, including the saved path cursor at 4400, the
sibling words at 4416 and 4424, signature records and decoder bank.
The caller supplies the chain exit and typed fixed fields. Tree-path
execution starts at the returned state.
