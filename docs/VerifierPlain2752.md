# Plain verifier chains for 2,752-byte signatures

[VerifierPlain2752](../src/VerifierPlain2752.lean) connects the accepted
[draw](VerifierLayerDraw2752.md), [decoder](VerifierLayerRank2752.md)
and [coverage check](VerifierLayerCheck2752.md) to the ordinary WOTS
prefix of each layer. The theorems live in
`Alias29.U2752.Verifier.Plain`.

## Signature fields and address

The [field reader](../src/VerifierPlainFields.lean) reads the first three
little-endian limbs of each unpacked 32-byte record. Each must encode a
value below 131 × 2¹²¹. `shape` checks the high radix and low width of
these fields in the fixed descriptors. `fromFields` proves that the
draw, decoder and checks preserve these words and that their three limbs
give the two low words and the high bit of the corresponding 129-bit node.

| Layer | Plain fields, numbered from 1 | Number of chains | Width |
| --- | --- | ---: | --- |
| HT0 | 48–59 | 12 | 54 |
| HT1 | 69–81 | 13 | 43 |
| HT2 | 91–102 | 12 | 54 |
| HT3 | 112–124 | 13 | 42 at digit zero, then 43 |

[VerifierPlainMark](../src/VerifierPlainMark.lean) executes the cut load
and mark construction from PC 8936. It checks the layer, tree, leaf and
digit address and the three signature words. For a decoded digit `d` of
width `w`, x15 starts at `w - 1 - d` and x16 counts down from `d`.

## Execution

* [`run`](../src/VerifierPlainGroup.lean) starts at PC 8920 with
  `LayerCheck.Ready`, the 12-bit leaf bound and the loaded node words.
  Four instructions save the layer, initialize the digit index and high
  mask, and set x9 to the first selector address.
* [`turn`](../src/VerifierPlainTurn.lean) runs one digit, including
  [the 39-word inline chain](../src/ChainDigitInline.lean) at PC 9020.
  The endpoint is the evaluation of `ChainDigit.ideal` for the given
  hash function. A zero-length chain keeps the signature node.
* [`store`](../src/VerifierPlainSave.lean) starts at PC 9176. It writes
  two 64-bit endpoint words, appends bit 128 to the mask in x24 and
  advances x25. The branch returns to 8936 or reaches 9212.
* `runPrefix` handles any number of leading plain digits, including zero.
  `run` reaches PC 9212 with the full [`PairWrite.Bank`](../src/PairWriteCode.lean)
  in memory and registers. The control rows, rank tables, saved path and
  sibling, and decoded digits all survive. The only possible memory
  changes are the HASH workspace at `[4096,4192)` and the endpoint words
  at `[5648,5648+16*k)` for `k` completed chains.

The shared parts of [ChainDigitSteps](../src/ChainDigitSteps.lean) and
[ChainDigitRound](../src/ChainDigitRound.lean) now apply to the first
39 words. Their standalone theorems still include the original RET.

## Costs and scope

For `k` plain digits summing to `n`, the segment from PC 8920 takes
`4 + 51*k + 19*n` instructions, `4 + 51*k + 151*n` cycles and exactly
`n` one-block HASH calls. `total` shows that `n` plus the nine remaining
digit values equals the layer's decoded sum.

`fromDraw` begins at the common entry PC 8188. It assumes the draw inputs
and rank bank, a successful draw, an in-range quotient and reconstructed
sibling, full coverage and the plain field bounds above. It adds the
exact draw and rank costs, the 142 instructions and 181 cycles of the
checks, and one compression for the initial draw. Pair writing and the
nine absorbing chains begin after this segment.
