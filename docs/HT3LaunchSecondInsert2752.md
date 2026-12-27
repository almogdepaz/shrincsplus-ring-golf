# HT3 from the fourth seek to the second parent insertion

[FourthSeek.second_insert](../src/HT3LaunchSecondInsert2752.lean)
continues [the seek on frame 515](HT3LaunchFourth2752.md) with the
same fixed answer function. Both images run in lazy mode (`x7 = 0`).
The next two HASH calls have the following exact cost.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Test frame 515 and enter the tip | 6 | 6 | 0 |
| Hash leaf three and store its first entry | 62 | 209 | 1 |
| Advance END across the empty twin list | 4 | 4 | 0 |
| Resume at frame 257 | 6 | 6 | 0 |
| Match the two stored labels and save CUR | 19 | 19 | 0 |
| Hash the matched pair and store the result | 43 | 190 | 1 |
| Advance END and branch to resume | 4 | 4 | 0 |
| **Total** | **144** | **438** | **2** |

## Requests and records

[FourthSeek.fresh](../src/HT3LaunchFourthTip2752.lean) reads frame
515 from the installed heap. START and END both equal `0x4bbf88`,
so the nonce is zero. The triple begins at `0x800d8`, the header is
`0x33100` and the modulus from frame 257 is one.
[FourthSeek.words](../src/HT3LaunchFourthStore2752.lean) identifies
all eight request words using memory at the first seek on frame 256.
The reduced reply occupies two doublewords, followed by zero child,
label and twin fields. The new END is `0x4bbfa8`.

[FourthSeek.second_pair](../src/HT3LaunchSecondPair2752.lean) reaches
the matched handler after 97 instructions, 244 cycles and one HASH.
STEP stays one and CUR advances to `0x4bbe40`. The two records at
`0x4bbe20` and `0x4bbf88` supply the pointers in `x17` and `x18`.
[FirstRight.pair](../src/HT3LaunchSibling2752.lean) works for equal
labels at arbitrary valid first slots. The same module proves the
four-instruction empty twin scan used at both insertions.

[SecondPair.words](../src/HT3LaunchSecondTable2752.lean) reconstructs
the parent packet from header `0x13200`, the original tree word, the
two reduced tip replies and two zero words. The parent record starts
at `0x48f7f8` and holds the reduced reply, both child pointers and
zero label and twin fields. Frame 257 now has END `0x48f818`.

## Loader bounds

[Loaded.second_insert](../src/HT3LaunchSecondLoaded2752.lean) includes
the earlier prefix from frame 256. It uses five HASH blocks,
`456 + k` instructions and `1191 + k` cycles, with the earlier `k ≤ 30`.

| Theorem | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_second_insert` | 29,276,963 | 87,097,874 | 380,729 |
| `signer_second_insert` | 31,226,955 | 89,049,102 | 380,729 |

The signer retains all 389,340 mark witnesses. Execution stops at
resume (`0x13c4` for keygen, `0x5a84` for signing), before returning
from frame 257 to frame 128. The remaining traversal is open.
