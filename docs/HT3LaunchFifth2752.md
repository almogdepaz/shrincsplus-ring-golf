# HT3 from frame 257 to the fifth seek

[SecondInsertion.fifth](../src/HT3LaunchFifth2752.lean) continues
[the first insertion in frame 257](HT3LaunchSecondInsert2752.md).
Both images use lazy mode (`x7 = 0`) and the loader's fixed answer
function. The suffix takes exactly **147 instructions, 294 cycles
and one HASH block**.

## Runtime checkpoints

Counts are cumulative from resume on frame 257, before executing
the instruction at each listed PC. The frame number is
`(x4 - 0x92000) / 64`.

| Event | Keygen PC | Signer PC | Frame | Instructions | Cycles | HASH blocks |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Resume from the right child | `0x13c4` | `0x5a84` | 257 | 0 | 0 | 0 |
| Enter the matched handler | `0x1508` | `0x5bc8` | 128 | 25 | 25 | 0 |
| Test the empty twin list | `0x15b4` | `0x5c74` | 128 | 68 | 215 | 1 |
| Resume from the left child | `0x13c4` | `0x5a84` | 128 | 72 | 219 | 1 |
| Seek after the empty STEP-zero draw | `0x137c` | `0x5a3c` | 64 | 93 | 240 | 1 |
| Seek right | `0x137c` | `0x5a3c` | 129 | 111 | 258 | 1 |
| Seek left | `0x137c` | `0x5a3c` | 258 | 129 | 276 | 1 |
| Seek left | `0x137c` | `0x5a3c` | 516 | 147 | 294 | 1 |

## Why the draw matches

[SecondInsertion.returning](../src/HT3LaunchReturnSource2752.lean)
recovers STEP one and CUR zero from the first ascent. It follows the
record in frame 256 through the right subtree. Both this record and
the record in frame 257 use modulus one, so both labels are zero for
every HASH reply. The match saves CUR `0x48f470` in frame 128.

[ReturningRight.insert](../src/HT3LaunchLazyJoin2752.lean) works for
any matching first right draw into an empty nonroot parent satisfying
its layout and port conditions. Resume and comparison take 6 and 19
instructions. The HASH and store take 43 instructions and 190 cycles,
then the empty twin scan takes four ordinary instructions.
[read_empty](../src/HT3LaunchEmptyRead2752.lean) recovers all four
stored doublewords and the unchanged memory.

[The frame 128 insertion](../src/HT3LaunchInsert1282752.lean) uses
header `0x10003200`, the original tree word, both limbs of each child
reply and two zero words. The new record at `0x3c3030` stores the
reduced reply, child pointers `0x48f450` and `0x48f7f8`, a label
computed modulo 16 from the low 120 bits, and a zero twin. END moves
to `0x3c3050`. The label can vary. Frame 64 has STEP zero on return
so its partner range is empty regardless of that label.

[LiveHeap](../src/HT3LaunchLiveHeap2752.lean) carries the tree word,
persistent registers and unchanged triple, frame and link memory.
Each return lists its changed doublewords.
[Seeking.down](../src/HT3LaunchLiveDescent2752.lean) checks installed
bounds and child links with the actual STEP and CUR. Each descent
takes 18 instructions and preserves memory.

## Loader bounds

[Loaded.fifth_seek](../src/HT3LaunchFifthLoaded2752.lean) starts at
the first seek on frame 256. It uses six HASH blocks, `603 + k`
instructions and `1485 + k` cycles, with the earlier `k ≤ 30`.

| Theorem | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_fifth_seek` | 29,277,110 | 87,098,168 | 380,730 |
| `signer_fifth_seek` | 31,227,102 | 89,049,396 | 380,730 |

The signer retains all 389,340 mark witnesses. Execution stops
before testing frame 516. The fifth tip and later traversal remain open.
