# Checking a decoded verifier layer

[VerifierLayerCheck2752](../src/VerifierLayerCheck2752.lean) starts at
PC 8712 in the [2,752-byte image](VerifierImage2752.md). It covers the
sibling carry, the range check and all nine coverage digits. The theorems
live in `Alias29.U2752.Verifier.LayerCheck`.

## Inputs and sibling reconstruction

The starting hypothesis `LayerDraw.Decoded s t l x v` comes from the
[split decoder](VerifierLayerRank2752.md). Here `s` precedes the draw,
`t` is the machine at 8712 and `v` is the successful draw entry. The
other input is the bound on the unpacked field `140 + l`. Its first two
words, at `12640 + 32*l` and the next eight-byte offset, encode a quotient
`q < fieldRadix l`. The decoded state preserves both words from `s`.

[VerifierLayerCarry](../src/VerifierLayerCarry.lean) executes REMU on x29
and the row's `newCT l` word. The result is `v.carry`. The next seven
instructions form `n = q * newCT l + v.carry` in x7 and x6.
[VerifierLayerCheckWords](../src/VerifierLayerCheckWords.lean) proves
the intermediate fits 128 bits over the entire field range. Its
`recover` theorem also proves that dividing a valid sibling into its
quotient and carry and recombining gives back exactly that sibling.

| Layer | Field radix | Carry modulus | Required upper bound on n |
| --- | --- | ---: | --- |
| HT0 | 1263 × 2¹⁰¹ | 54,398 | 131 × 2¹²⁰ |
| HT1 | 1237 × 2¹⁰⁰ | 55,563 | 131 × 2¹¹⁹ |
| HT2 | 1233 × 2¹⁰⁰ | 55,713 | 131 × 2¹¹⁹ |
| HT3 | 1242 × 2¹⁰¹ | 55,304 | 131 × 2¹²⁰ |

An input equal to the upper bound fails. On success the two words are
saved at 4416 and 4424 for the first parent after the leaf.

## Coverage and exits

[VerifierLayerCheckRows](../src/VerifierLayerCheckRows.lean) supplies the
two flag constants and nine biases from the loaded control row, together
with the last nine digits written at the end of the decoder window.
[CoverageRun](../src/CoverageRun.lean) factors out `Inline.run` for the
first 19 code words. These execute 115 instructions costing 142 cycles.
The standalone call adds RET. The [verifier](../src/VerifierLayerCoverage.lean)
branches on x12 and checks `(layer l).Covers v.word`.

| Theorem | Condition | Final PC | Instructions | Cycles |
| --- | --- | ---: | ---: | ---: |
| `rejectHigh` | Sibling at or above its bound | 8792 | 21 | 33 |
| `rejectCoverage` | In range, missing coverage | 8916 | 145 | 184 |
| `advance` | In range, full coverage | 8920 | 142 | 181 |

The costs start at PC 8712. No path uses HASH. Both rejection paths
execute HALT with status 1, including that instruction in the counts.
The first preserves all memory. The second preserves the two sibling
stores and all other memory from the decoder.

On success `Ready` exposes the sibling, the count of plain chains in x3,
the row and layer in x4 and x23, the leaf and tree in x26 and x27, and the
saved path at 4400. It also keeps the control rows, the loaded rank bank
and every decoded digit. The only writes relative to `t` are at 4416
and 4424. The next instruction starts the plain chains.
