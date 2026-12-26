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

## Owner seek in the signer

[SignOwnerSeek](../src/SignOwnerSeek.lean) checks the three
`_read` copies used by [the owner generator](../generators/owner_image_2752.py).
The owner's tip has nine fewer instructions. Four words in `_read`
differ from HT3. Indices 3 and 63 branch to full at index 150.
Indices 47 and 50 jump to matched at index 90. The other destinations
keep their table indices. All cycle counts remain as above.

| Owner height | Seek | Resume | Tip | Matched | Full |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | `0x7798` | `0x77e0` | `0x789c` | `0x7900` | `0x79f0` |
| 5 | `0x7f7c` | `0x7fc4` | `0x8080` | `0x80e4` | `0x81d4` |
| 6 | `0x87e0` | `0x8828` | `0x88e4` | `0x8948` | `0x8a38` |

For `site : Alias29.U2752.OwnerSeek.Site base`, `site.code` checks the
65 words against the signer image. `site.shared` supplies the common
join, resume, range, scan, compare, skip and advance proofs. Each use
of `TopSeek.Shared.segment` checks equality of the entire instruction
slice for both layouts. `site.seek`, `site.batch_draw` and `site.matched`
execute the four changed branches. `site.partners` applies the same
first-match and exhaustion argument to the owner's matched address.

`site.initial_root` checks the 13-cycle descent from x4 = x6 = 0x101040
to x4 = 0x101080 using x7 = 0 and the three initial LEFT, STEP and CUR
field values. The frame and slot span assumptions for subsequent
visits remain local to their respective path theorems.

## Lower-layer seek in the signer

[SignLowerSeek](../src/SignLowerSeek.lean) checks all three lower-layer
copies of `_read`. HT0 uses the 65 HT3 words. The two-query tip on HT1
and HT2 moves matched and full sixteen instructions later.

| Layer | Seek | Resume | Tip | Matched | Full |
| --- | ---: | ---: | ---: | ---: | ---: |
| HT0 | `0x3954` | `0x399c` | `0x3a58` | `0x3ae0` | `0x3bd0` |
| HT1 | `0x4428` | `0x4470` | `0x452c` | `0x45f4` | `0x46e4` |
| HT2 | `0x4f2c` | `0x4f74` | `0x5030` | `0x50f8` | `0x51e8` |

`TopSeek.middleCode` maps the four distinct owner jumps to their HT1
and HT2 encodings. The map fixes every word of `TopSeek.code`. It
therefore also fixes any owner slice identical to the corresponding
HT3 slice. `LowerSeek.Site.either` and `LowerSeek.ht0_at` verify all
three complete slices against the signer image. As for the owners,
`site.shared` provides the common join, resume, range and scan proofs.
`TopSeek.Shared.initial_root` handles the first 13-cycle descent for
all layouts. The lower layers use the same 0x92040 root and 0x92080
first child as HT3.

`LowerSeek.Site.partners` checks the first matching label or an
exhausted row with the same 4n + 5 cycle bound. It assumes the current
frame lies in [0x92000,0xb2000), the draw is an aligned entry, and the
cursor and end bound an aligned row of n 32-byte slots at or above
0x80000. It preserves x2 and memory outside the frame region, including
the row coordinates, saved reveal cursor and division tables. A match
leaves x17 and x18 aligned with at least 24 bytes in range. Continuing
to the path reader still requires the tree to accept a pair and its
linked children to satisfy the path invariant.

## First draw at a fresh join

`TopSeek.Shared.first_child` starts at instruction 6 after the seek
tests. In lazy mode with a zero step and cursor, it returns to seek
after 12 instructions and 12 cycles. Register x4 holds the zero-extended
left child pointer. The heap base is a parameter, so the same result
applies to an internal node in any of the checked trees.
