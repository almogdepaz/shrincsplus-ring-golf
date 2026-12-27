# Typed inputs for the verifier layer

[LayerFields.advance](../src/VerifierLayerFields2752.lean) takes the
[unpacked records](VerifierUnpack2752.md), a draw entry at PC 8188 and
the loaded rank bank. With an accepted draw, a valid reconstructed
sibling and full coverage, execution reaches PC 9212. The endpoint
bank uses the marks of the supplied signature. Both tables of decoded
records survive.

## Field numbers

The salt at field 0 has no record. The guard at field 1 is the first
record. Thus plain digit `i` in layer `l` uses mark
`Plain.first l - 2 + i` in the array of 131 marks.
[LayerFields.mark](../src/VerifierPlainWire.lean) checks both the
index bound and the 32-byte slot address. Each mark is below
`131 * 2^121`, including values with bit 128 set.

| Layer | Mark indices, zero based | Quotient field |
| --- | --- | ---: |
| HT0 | 46–57 | 140 |
| HT1 | 67–79 | 141 |
| HT2 | 89–100 | 142 |
| HT3 | 110–122 | 143 |

`quotient` identifies the two loaded words with `(w.leaf l).val`
and supplies the field bound to the [sibling check](VerifierLayerCheck2752.md).
`combined` multiplies that quotient by the layer's carry modulus and
adds the draw carry. This value must still be below the sibling radix.
A valid quotient alone does not ensure that the last bucket is full.

## Preservation and cost

[Records.keep_regions](../src/VerifierLoadedWords.lean) requires
agreement only on the fixed records at `[8192,12768)` and the path
records at `[20480,21632)`. The earlier contiguous `Records.keep`
follows from it. The 21 or 22 decoded words starting at 16384 lie
between these two regions. The HASH workspace, saved cursor, sibling
and plain endpoint stores all lie below 8192.

For `m` plain digits adding to `n`, the exact cost after the
[draw and split decoder](VerifierLayerRank2752.md) is 142 instructions
and 181 cycles for the checks plus [the plain chains](VerifierPlain2752.md)
at `4 + 51*m + 19*n` instructions and `4 + 51*m + 151*n` cycles.
Including the draw, the total is `1 + n` HASH blocks. The execution
equality holds for every remaining fuel. The theorem leaves the entry
pair and success conditions to the caller. Pair writing starts at 9212.
