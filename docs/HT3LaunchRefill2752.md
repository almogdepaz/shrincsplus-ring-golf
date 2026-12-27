# HT3 first nonempty tip refill

[Loaded.refill64](../src/HT3LaunchRefillLoaded2752.lean) runs both
official images through one additional HASH on either outcome of
[the frame 64 comparison](HT3LaunchRoute2752.md). The match still
reaches seek 520. A miss now reaches resume 512 with two tip records.

## Recovering the cursor

[SavedDraw](../src/HT3LaunchInsertFrame2752.lean) tracks two live
doublewords from the first insertion. Saving CUR `0x4bbb70` at
frame 256 preserves STEP one. Frame 513 retains START `0x4bbcb8`.
The stronger [third](../src/HT3LaunchThird2752.lean) and
[fourth](../src/HT3LaunchFourth2752.lean) seek results carry these
facts for the same run as the original theorems.

[Prepared.reload](../src/HT3LaunchReload2752.lean) brings the two
words through the remaining insertions and the miss. At frame 256
the saved cursor is one slot past frame 512's START `0x4bbb50`, so
the exhausted draw advances STEP to two and clears CUR. The machine
descends left to 512 with space for another record.
[Reload.words](../src/HT3LaunchReloadTip2752.lean) recovers the
eight input words from the loaded state. The nonce is now one.

## Appending to a list

[AppendTip.offer](../src/HT3LaunchOffer2752.lean) derives the nonce
from START and END for a list with `n` older entries. It hashes the
actual tip packet, writes the new record and places the scan cursor
at START. [Offered.resume](../src/HT3LaunchAppend2752.lean) advances
END while retaining the heap, mark bank and the new record's zero
label even when the scan sets a twin flag.

[Layout.lazy_run](../src/HT3LaunchLazyTwins2752.lean) prices the
scan for any list length. A mismatch costs five instructions if
the low limb differs and seven if only the high limb differs. A
complete match costs nine and stops the scan after flagging both
records. Reaching END without a match costs one more instruction.
Saving END and returning in lazy mode always costs three.

## Execution costs

The table gives cumulative costs from the end of the comparison.
PC pairs show keygen first and signing second. The final three miss
rows are alternatives for the single older entry.

| Event | PCs | Instructions | Cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| Match, seek 520 | `0x137c` / `0x5a3c` | 140 | 287 | 1 |
| Miss, seek 256 | `0x137c` / `0x5a3c` | 66 | 66 | 0 |
| Advance STEP, seek 256 | `0x137c` / `0x5a3c` | 96 | 96 | 0 |
| Seek 512 | `0x137c` / `0x5a3c` | 114 | 114 | 0 |
| Start tip HASH | `0x1480` / `0x5b40` | 120 | 120 | 0 |
| Start twin scan | `0x15b4` / `0x5c74` | 182 | 329 | 1 |
| Resume 512, low mismatch | `0x13c4` / `0x5a84` | 191 | 338 | 1 |
| Resume 512, high mismatch | `0x13c4` / `0x5a84` | 193 | 340 | 1 |
| Resume 512, twin | `0x13c4` / `0x5a84` | 194 | 341 | 1 |

[Continued.cost](../src/HT3LaunchRefilled2752.lean) gives the four
possible suffix lengths. Both loader prefixes have 380,738 HASH
blocks at this cut. The following maxima include the longer twin path.

| Theorem | Maximum instructions | Maximum cycles |
| --- | ---: | ---: |
| `keygen_refill64` | 29,277,968 | 87,100,202 |
| `signer_refill64` | 31,227,960 | 89,051,430 |

All 389,340 signer mark witnesses survive. On a miss, the new slot
is `0x4bbb70` and END becomes `0x4bbb90`. The next comparison at
frame 256 still needs the label of the first record at frame 513.
