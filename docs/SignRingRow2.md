# Row-2 transfer in the 2,752-byte signer

[SignRingRow2](../src/SignRingRow2.lean) proves
`Alias29.U2752.Signer.Scan.Row2.run` from `row2` at `0x6cf8` to the
[menu clear setup](../src/SignStoreMenu.lean) at `0x6d8c`. This is the
end of [`ring`](../generators/sign_image_2752.py) after the ordinary
rows have run.

The starting state must have x2 equal to `0x18d0` and a height
`h` of 4, 5 or 6 in the word at address 4,376. Register x19 must point
to an eight-byte-aligned buffer at or above `0x80000` with room for
`8 * 2^h` records of 32 bytes each within machine memory.

| Destination | Source | Count | Destination stride |
|---|---|---:|---:|
| Field 1 at `0x70018` | `0x2000` | 1 | |
| Sibling fields 4 through 47 at `0x70060` | `0x2060` | 44 | 24 |
| Row labels at `0x44000` | Entry x19 | `8 * 2^h` | 32 |

Each copy transfers three eight-byte words. Both loops advance the
source by 32 bytes per iteration. `Output` identifies the value of every
copied word in terms of entry memory and preserves every other word,
including the final eight bytes of each row record. `Output.keep`
specializes this frame to the retry words, bitmap and saved state.
At exit, x2 still points to the state and x26 contains `2^h`.

[SignRingCopy](../src/SignRingCopy.lean) checks the instruction words
against `Signer.image` and proves each ten-instruction iteration.
[SignRingWalk](../src/SignRingWalk.lean) proves alignment, bounds and
separation of reads and writes throughout the loops. The two setup
blocks take 12 and 5 instructions. The complete transfer therefore
takes `457 + 80 * 2^h` instructions and cycles with zero HASH calls.

| Height | Owners | Row labels | Transfer cycles |
|---:|---:|---:|---:|
| 4 | 16 | 128 | 1,737 |
| 5 | 32 | 256 | 3,017 |
| 6 | 64 | 512 | 5,577 |

The input hypotheses remain obligations for the preceding ordinary
ring search. The cycle counts stop before menu clearing.
