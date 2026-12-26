# HT3 seek and partner scan

The `Alias29.U2752.TopSeek` theorems cover the 65 instructions of
`_read` in [the shared tree generator](../generators/ht3_image_2752.py).
[TopSeekCode](../src/TopSeekCode.lean) checks the words against keygen
at `0x137c` and the signer at `0x5a3c`. Each `loc base i` below is a
word index from that image's seek PC. Every step costs one ordinary
cycle. The paths contain no hash calls.

| Index | Keygen | Signer | Boundary |
|---:|---:|---:|---|
| 0 | `0x137c` | `0x5a3c` | seek |
| 6 | `0x1394` | `0x5a54` | join |
| 18 | `0x13c4` | `0x5a84` | resume |
| 24 | `0x13dc` | `0x5a9c` | have |
| 38 | `0x1414` | `0x5ad4` | scan |
| 39 | `0x1418` | `0x5ad8` | partner |
| 51 | `0x1448` | `0x5b08` | advance |
| 55 | `0x1458` | `0x5b18` | batch_draw |
| 65 | `0x1480` | `0x5b40` | tip |
| 99 | `0x1508` | `0x5bc8` | matched |
| 159 | `0x15f8` | `0x5cb8` | full |

[TopSeekDispatch](../src/TopSeekDispatch.lean) checks the order of tests.
The root reaches join in one cycle. A full nonroot reaches full in four
cycles. A nonfull nonroot takes six to reach tip or join. At join, a
saved cursor goes to have in nine cycles. Without one, batch mode takes
ten cycles to reach batch_draw and lazy mode takes twelve to descend
and resume seek. `initial_root` combines the two steps for the first
descent to heap index two in 13 cycles. Its inputs are the root and mode
registers and the three 32-bit LEFT, STEP and CUR fields.

[TopSeekRows](../src/TopSeekRows.lean) checks the parent reload in six
cycles and the batch length test in nine or ten. From have, lazy mode
takes nine cycles to set up scan. Batch mode tests the draw against the
completed length before clipping its partner range. It takes 11 cycles
to reach advance or 13 or 14 to reach scan. These formulas use the
actual RV64 words, shifts and unsigned comparisons.

[TopSeekPartner](../src/TopSeekPartner.lean) checks the draw label load
in one cycle. From partner, `partners` proves that any aligned, in-bounds
range of n slots ending at x22 either

- returns the first equal label at position i, writes the next cursor,
  and reaches matched with the ordered pair in x17 and x18 in 4i + 9
  cycles (`found`), or
- exhausts all n slots, increments STEP, clears CUR and returns to seek
  in 4n + 5 cycles (`exhausted_range`).

Both paths fit 4n + 5 cycles, including the empty range. Only the word at
x4 + 24 may change. The proofs preserve the hash ports, root pointer,
mode, tree control and saved link registers.

The local steps take the relevant frame and slot spans as inputs.
`word_eq_getWord32` relates field reads to ordinary 32-bit frame
readback. A full tree execution still needs to establish the dynamic
pointer bounds, relate the running frame fields to the tree model and
bound the number of visits across seek, tip, matched and batch.
