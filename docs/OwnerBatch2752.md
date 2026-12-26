# Lower and owner batch dispatch

In `Alias29.U2752.OwnerBatch`, the index `i` and seek address `b`
come from [the six matched-pair sites](OwnerMatched2752.md).
All labels below use instruction indices from `b`.

| Tree | Seek | Matched index | Full | Combine | Filter | Miss |
| --- | --- | ---: | --- | --- | --- | --- |
| HT0 | `0x3954` | 99 | `0x3bd0` | `0x3c1c` | `0x3cdc` | `0x3dfc` |
| HT1 | `0x4428` | 115 | `0x46e4` | `0x4730` | `0x47f0` | `0x4910` |
| HT2 | `0x4f2c` | 115 | `0x51e8` | `0x5234` | `0x52f4` | `0x5414` |
| Owner 4 | `0x7798` | 90 | `0x79f0` | `0x7a3c` | `0x7afc` | `0x7c1c` |
| Owner 5 | `0x7f7c` | 90 | `0x81d4` | `0x8220` | `0x82e0` | `0x8400` |
| Owner 6 | `0x87e0` | 90 | `0x8a38` | `0x8a84` | `0x8b44` | `0x8c64` |

The [HT3 proof](TopBatch2752.md) now checks each inner loop from a
13-word slice. Its existing theorem statements remain available.
`OwnerBatchCode2752` reuses the checked instructions for finishing a
list, emitting pointers and filtering them. The surrounding branches
are proved separately for the extra twin test, the root-pair skip
and the three different distances back to seek.

## Execution paths

* At full (`i+60`) with x7 zero, `full` requires x26 zero, copies x28
  to x4 and sets x7 to one before jumping to seek. `veto` handles
  nonzero x26 and returns zero via the link stored at x3. Both paths
  take five instructions and leave memory unchanged.
* With x7 nonzero and a valid metadata frame, `finish_list` copies END
  to COMPLETE and tests LEFT. A nonzero LEFT dispatches to combine
  (`i+79`) in five instructions.
* For a nonroot tip, `finish_tip` derives the original pointer and
  TWIN sequence from the records. It emits all pointers in order,
  filters the output in place and updates USED. It takes at most
  `21 + 13*n` instructions for `n` records.
* From filter (`i+127`) on any nonroot frame, `filter_run` takes the
  observed pointer and TWIN sequence and keeps the pointers with
  zero flags in their original order. For `n` input pointers and
  `r` survivors, this takes `8 + 5*n + 3*r` instructions on the
  combine exit and `10 + 5*n + 3*r` on the seek exit.
* At the root, `root_return` reaches miss (`i+199`), loads the saved
  link and returns zero in four instructions. Both return proofs
  require a valid doubleword load at x3 and expose the actual JALR
  destination, with bit zero cleared.

Cycle counts equal instruction counts. The tip and filter results
specify register preservation, 32-bit and 64-bit memory effects and
the next frame address. Their assumptions are the aligned, bounded
and ordered spans in `TopBatch.Tip` or `TopBatch.Listed` and the
associated metadata. The internal pair search between combine and
filter is a separate execution path.
