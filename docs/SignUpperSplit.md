# Split search for the upper signer callbacks

[SignUpperSplitData](../src/SignUpperSplitData.lean) gives the table
interface and reference ranks under
`Alias29.U2752.Signer.UpperDecode`. The signer uses the following
parameters for its two halves.

| Layer | Entry | Sum | Left length | Right length | Ordinary width | First width |
|---|---|---:|---:|---:|---:|---:|
| HT1 | `0x278c` | 396 | 11 | 11 | 43 | 43 |
| HT2 | `0x2d54` | 434 | 11 | 10 | 54 | 54 |
| HT3 | `0x32b0` | 397 | 11 | 11 | 43 | 42 |

The ordinary count rows have base `0x10000` for width 43 through
sum 397 and `0x28000` for width 54 through sum 435. HT3 additionally reads a narrow left
count 4,096 bytes past the ordinary row. `Table` describes these
loads using `Uniform2752.Rank.ways`. `selected_spec` proves that
the reference search reaches a nonempty block for every input
rank below its layer's count. `output` identifies the two
concatenated half results with the reference unranking.

[SignUpperSplitSearch](../src/SignUpperSplitSearch.lean) checks
the load, multiply, compare and subtract loop against each of the three
signer instruction ranges. For selected left sum `j`, the search takes
at most `20*j + 13` cycles. This includes skips over empty blocks.
[SignUpperSplitCalls](../src/SignUpperSplitCalls.lean) checks the
transfer to the shared divider at `0x151c` and both calls to `0x20b0`.
The divisor fits in 63 bits, and both returned ranks fit in 64 bits.
On HT3 the first call adjusts the left pointer down by 4,096 bytes
so the decoder can read the ordinary suffix counts.

[SignUpperSplit](../src/SignUpperSplit.lean) proves `decoded` given
the split entry PC, the two starting row pointers in x8 and x9,
the count table, the input rank in the register pair and its range.
The theorem assumes the `Half` contract for the decoder body.
It reaches the screen at `0x27f8`, `0x2dc0` or `0x3324`, respectively,
in at most `3070 + 20*j` cycles, including both decoder bodies.
Since `j` is bounded by the layer sum, this is at most 11,750 cycles.

The 21 or 22 doublewords starting at `0x42000` contain the reference
`Uniform2752.CountScreen.unrank` digits. Memory outside those words
and registers x2 and x31 are unchanged. Register x1 holds the screen
entry, x13 points just past the digits and x14 is zero.

## Executable decoder

[SignUpperDecode](../src/SignUpperDecode.lean) supplies the proof of
both calls from [SignHalfUpper2752](../src/SignHalfUpper2752.lean).
`UpperDecode.run` now needs only the entry PC, the two pointers,
the table and the rank conditions described above. `bound` derives
the uniform 11,750-cycle limit, and `Filled.table` proves that a
decoded word preserves all upper count tables, including those used
at another layer.
