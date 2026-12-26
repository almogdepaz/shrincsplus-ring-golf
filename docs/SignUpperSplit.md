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
