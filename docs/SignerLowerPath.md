# Lower signer paths

[SignLowerPath](../src/SignLowerPath.lean) proves
`Alias29.U2752.Signer.Scan.Lower.to_reveal` for a single successful
tree selection in the [2,752-byte signer](SignerImage2752Run.md).
It starts immediately after the result dispatch and ends at the
first instruction of the next reveal. The proof uses the two node
pointers returned in x17 and x18. The [HT3 path](SignerHT3Path.md)
instead starts with a pair saved in the initial heap.

| Layer | Entry | Reveal | Row word | Row range | Internal edges | Carry divisor | Carry field | Nonce field |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| HT2 | `0x1c9c` | `0x1d68` | 4344 | 0–511 | 8 | 55,713 | 142 | 136 |
| HT1 | `0x1e24` | `0x1f0c` | 4336 | 0–959 | 9 | 55,563 | 141 | 135 |
| HT1 | `0x1e24` | `0x1f0c` | 4336 | 960–991 | 8 | 55,563 | 141 | 135 |
| HT0 | `0x1f88` | `0x2054` | 4328 | 0–511 | 8 | 54,398 | 140 | 134 |

## Inputs and instructions

[SignLowerPick](../src/SignLowerPick.lean) checks all three instruction
sequences against the image. Register x2 points to `0x18d0`. With
`k` path fields already used, the word at `0x1908` holds
`0x710e0 - 24*k`. Adding the internal edges must fit in 32 fields.

The `Trail` premise describes the pointer pairs along the selected
path. Both records at each step are doubleword aligned, start at
or above `0x80000`, and fit in guest memory. At each internal edge
the selected record contains the next two 32-bit pointers at offset
16. The bit being tested selects the record. HT1 subtracts 480 from
rows at or above 960 and starts one bit lower for those rows.

[SignLowerDivide](../src/SignLowerDivide.lean) proves the halfword
load, optional HT1 override, call to the shared divider at `0x151c`
and quotient arithmetic. The `Table` premise requires positive
halfwords in the layer's row. The image has the following entries.

| Layer | Base | Halfwords in traversal order |
| --- | --- | --- |
| HT2 | `0xffb340` | 90, 512, 512, 128, 120, 32, 32, 8 |
| HT1 | `0xffb320` | 78, 512, 512, 256, 131, 32, 17, 16, 1 |
| HT0 | `0xffb300` | 124, 512, 512, 128, 128, 32, 16, 16 |

HT1 always uses one on the final internal edge, including the
short route where the loaded halfword is 16.

## Outputs

[SignLowerWalk](../src/SignLowerWalk.lean) proves that each edge
backs the cursor up by 24 bytes and stores both limbs of the HT3
`encoded` operation on the sibling label. `Strip` gives the result
of every such write in the final memory. The leaf sibling supplies
the quotient for the carry field and the remainder for `0x18f0`.
The low 32 bits at offset 16 of the chosen leaf supply the nonce.
The final cursor is written to `0x1908`.

`Output.frame` preserves earlier path fields, the tree and all
other words outside the reserved path range, the two carry limbs,
the nonce, the target and the cursor. `Output.keep` specializes it
to retry data and the history bitmaps. There is no HASH in this
segment. The upper bounds include the division subroutine.

| Internal edges | Instructions | Cycles |
| --- | --- | --- |
| 8 | 6,151 | 6,277 |
| 9 | 6,835 | 6,976 |

The caller must establish the trail, table and cursor premises.
The tree call, result dispatch, subsequent reveal and a comparison
with the abstract path encoding lie outside this theorem.
