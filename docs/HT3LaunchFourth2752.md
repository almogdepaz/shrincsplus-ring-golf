# HT3 from frame 514 to frame 515

[Loaded.fourth_seek](../src/HT3LaunchFourth2752.lean) follows both
images from the first parent seek on frame 256 to the seek on frame
515. It uses the loader's fixed answer function throughout. The run
uses three HASH blocks, `312 + k` instructions and `753 + k` cycles,
where `k ≤ 30`.

## The third tip

[FourthSeek.suffix](../src/HT3LaunchFourth2752.lean) splits the run
at [the seek on frame 514](HT3LaunchDown2752.md). The remaining
segment uses one HASH block, `107 + j` instructions and `254 + j`
cycles, where `j ≤ 8` counts the twin scan.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Test frame 514 and enter its tip | 6 | 6 | 0 |
| Hash leaf two and write the first list entry | 62 | 209 | 1 |
| Scan the empty twin list and advance END | `j` | `j` | 0 |
| Resume at frame 257 with STEP zero and an empty partner range | 21 | 21 | 0 |
| Descend to frame 515 | 18 | 18 | 0 |

[ThirdSeek.tip](../src/HT3LaunchThird2752.lean) reads the installed
frame. Its header is `0x23100`, the triple starts at `0x80090`, and
START and END both equal `0x4bbe20`. The nonce is zero. The modulus
comes from parent 257 and equals one.

[ThirdTip.words](../src/HT3LaunchThirdStore2752.lean) identifies all
eight request words using memory at the first parent seek, including
the tree word at `0x2008`. The four doublewords at `0x4bbe20` hold
the reduced reply, two zero child fields, a zero label and a zero
twin field. At frame 515 the record is still present, frame 514's
END is `0x4bbe40`, and frame 257 has STEP one and CUR zero.

## State at the next seek

[FourthSeek.installed](../src/HT3LaunchFourth2752.lean) recovers the
HASH ports, root pointer, stack, saved link and initialized frame
data. The frame readback excludes the doublewords at offset zero
in frames 512, 513, 514 and 256, and at offset 24 in frames 256,
128 and 257. The triple buffer and tree word still match the first
parent seek.

| Loader theorem | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_fourth_seek` | 29,276,819 | 87,097,436 | 380,727 |
| `signer_fourth_seek` | 31,226,811 | 89,048,664 | 380,727 |

The signer theorem carries all 389,340 mark witnesses through the
same endpoint. The run ends before testing frame 515. The fourth
tip and the subsequent traversal remain open.
