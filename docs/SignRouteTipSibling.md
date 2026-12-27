# From the first lower-tree insertion to the second tip

[SignRouteTipSibling](../src/SignRouteTipSibling.lean) continues from the
[first insertion](SignRouteTip.md) at seek instruction 18. The results
are in `Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip`.

| Execution segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Reload parent and finish the empty partner range | 21 | 21 | 0 |
| Test the parent and descend right | 18 | 18 | 0 |
| Test the new child and enter the tip handler | 6 | 6 | 0 |
| Total | 45 | 45 | 0 |

`Saved.draw` reads the parent pointer and STEP from the original frame
installation. STEP zero makes the partner range empty. The common
[return path](TopSeekZero.md) leaves STEP one and CUR zero. The parent
still has room, so the next draw selects the adjacent child.
`Saved.next` follows both seek tests using the installed END, LIMIT
and LEFT fields. Only the parent's STEP and CUR doubleword changes
between the insertion exit and the second tip.

| Layer | Parent | Next child | Header | Next PC |
| --- | ---: | ---: | --- | --- |
| HT0 | 256 | 513 | `0x10100` | `0x3a58` |
| HT1 | 512 | 1025 | `0x11100` | `0x452c` |
| HT2 | 256 | 513 | `0x12100` | `0x5030` |

The next child has no entries. Its triple starts at `0x80048`.
`second_tip` proves the run from the initial seek with one HASH block
at HT0 or two at HT1 and HT2. `piece_second` accepts the search
continuation at this new entry with the same remaining allowance.

## Running the sibling tip

[Draw.issue and Draw.run](../src/SignRouteTipDraw.lean) apply to
any `TopHash.TipReady` frame at a lower tip PC. All three sites
share the first 30 instructions and the ECALL with HT3. These
instructions use the live list length `(END - START) / 32` as
the nonce and read the tree index at `0x2008`. The return frame
protects that index and memory outside `[0x2000, 0x2060)`.

[Second.words](../src/SignRouteTipNext.lean) gives the eight
packet words on the first draw from the adjacent child. Its
nonce is zero. The three high limbs of leaf one enter the header
at bits 40, 41 and 42. The other six limbs occupy words 2 to 7.
`Second.reduce` runs this query, the extra query on HT1 and HT2
and the [reply reduction](SignRouteTip.md). The parent still has
STEP one and CUR zero. `two_tips` counts both tips from the initial
seek to the second list load.

| Layer | Second list load | HASH blocks from initial seek | Block bound from tree request |
| --- | --- | ---: | ---: |
| HT0 | `0x3b44` | 2 | 570,413 |
| HT1 | `0x4658` | 4 | 917,687 |
| HT2 | `0x515c` | 4 | 570,415 |

[loaded_tips](../src/LowerLeafSibling.lean) starts at a lower
tree request with its count table. It includes the prologue,
[leaf builder](LowerLeafGroups.md), frame installation and both
tips. `TwoTips.endpoint` identifies the second ECALL input and
reduced answer with leaf one's pre-export state and the original
x11 tree index. The list offsets put the first record below the
mark buffers. `TwoTips.read` retains all leaf triples and the
selected mark buffer. `TwoTips.record`, `transfer` and `slots_eq`
preserve the first inserted record, caller words and offer count.

[AfterTwo](../src/SignRouteTipPair.lean) places the initial search
continuation at the second list load. `piece_two` charges both
tips and leaves the resumed search invariant unchanged.
`VisitData.Searches.of_two` connects this continuation to the
[loaded visit](../src/SignLoadedVisits.lean) interface. The second
tips add five blocks across the three layers, so `two_tip_price`
gives 5,375,275 plus the three remaining search allowances. The
continuation must still cover the second insertion, subsequent
draws and resumes after declined offers.
