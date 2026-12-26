# Lower-tree startup in the 2752 signer

The [startup theorems](../src/SignLowerStartup.lean) in
`Alias29.U2752.LowerFrames` cover the calls on the attached path.
Each theorem starts with one PC equality on the signer image.

| Layer | Caller | Tree | Leaf routine | Leaf return | Frame setup | Seek | Frames |
|---|---|---|---|---|---|---|---:|
| HT0 | `0x1f70` | `0x3748` | `0x3e08` | `0x3758` | `0x3780` | `0x3954` | 1,023 |
| HT1 | `0x1e0c` | `0x41ec` | `0x491c` | `0x41fc` | `0x4224` | `0x4428` | 1,983 |
| HT2 | `0x1c84` | `0x4d18` | `0x5420` | `0x4d28` | `0x4d50` | `0x4f2c` | 1,023 |

`to_leaves` takes five ordinary steps from the caller through the JAL
to the leaf routine. The tree saves the caller's return address at
`0xb2000` and the input tree index from x11 at `0xb2008`. The only
changed registers are x1 and x3. `entry` covers the four steps starting
at the tree itself, with an arbitrary incoming link.

`startup` begins separately at the leaf return PC. The intervening leaf
routine remains a separate proof obligation. The next ten instructions
initialize the HASH ports, copy the saved index to `0x2008` and set the
low half of `0xb2010` to 898,520, 1,090,041 or 1,328,199 respectively.
The cycle bound through the first child is 36 plus 74 per frame. This
includes the four-cycle multiply on a tip and 13 steps of [seek](TopSeek2752.md).

## Frame initialization

[The loop](../src/SignLowerFrames.lean) starts at heap index one and
uses the [lower schedules](../src/SignLowerRows.lean) checked against
the three image slices. The root has zero list capacity. Internal nodes
store a left child and tips store a pointer to a 72-byte triple. The
[common stores](../src/SignLowerInstall.lean) and [links](../src/SignLowerLinks.lean)
use the [HT3 layout](HT3Frames2752.md) at `0x92000 + 64*j`.
HT1 has 32 shallow tips at indices 992 through 1,023. Their triple
indices are `j - 32`. The deep tips start at index 1,024.

`Heap.fieldAt` specifies complete doublewords, including old halves left
by partial stores. [Readback](../src/SignLowerRead.lean) proves the
individual 32-bit loads and the 64-bit header for every frame. The first
seek therefore reads a left child of `0x92080`, STEP zero and CUR zero.
`startup` ends back at seek with x4 pointing at this child. `Ready`
retains x2, the control and port registers, the root and mode, the
initialized fields and all memory outside the two port setup writes
and the frame interval. No memory assumptions or HASH calls are needed
for either of the two execution segments.

## From the first child to the first tip

[The list bounds](../src/SignLowerRange.lean) apply to all three
schedules. The list pointer advances by 72 bytes per capacity unit
without wraparound. Every pointer is eight-byte aligned and stays
between `0xc0000` and `0xfcf000`, including the final cursor after all
frames. Every nonroot frame has positive capacity, so the initial
32-bit END is strictly below LIMIT.

[The descent](../src/SignLowerTip.lean) uses those bounds, field
readback and the image's seek and join steps. `to_tip` starts at
index two. Each internal frame takes six instructions to reach join
and twelve to descend to its left child. Six more instructions test
the first tip. The descent preserves memory throughout.

| Layer | Internal frames after root | Tip index | Tip PC | Header | Cycles since leaf return, at most |
|---|---:|---:|---|---|---:|
| HT0 | 8 | 512 | `0x3a58` | `0x0100` | 75,888 |
| HT1 | 9 | 1,024 | `0x452c` | `0x1100` | 146,946 |
| HT2 | 8 | 512 | `0x5030` | `0x2100` | 75,888 |

`first_tip` takes only the leaf return PC and ends before loading the
first triple. Its `First` result includes `Ready` and shows that START
and END coincide, so the initial nonce is zero. The tip points at
`0x80000`. All nine doublewords there agree with the leaf return state.
