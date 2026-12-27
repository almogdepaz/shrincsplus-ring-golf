# Returning to seek at frame 514

[HT3LaunchDown2752](../src/HT3LaunchDown2752.lean) continues from
[the first ascent](HT3LaunchUp2752.md). The lookup at frame 128
sees STEP one and CUR zero, so it chooses the right child at frame
257. The lookup there sees STEP and CUR zero, so it chooses the left
child at frame 514.

[TopSeek.descend_child](../src/TopSeekDescend.lean) proves the general
nonroot descent for either side. The frame must have room, a nonzero
left pointer, mode zero and no saved partner cursor. Six instructions
select the internal-node branch and twelve more load the child and
return to seek. The selected child address is LEFT plus 64 times the
low bit of STEP. No memory changes during either descent.

[The installed fields](../src/HT3LaunchBranchFields2752.lean) supply
the frame conditions in both images. The two descents add 36 cycles
and no further HASH calls to the first ascent.
[The keygen fuel bound](HT3LaunchDownBound2752.md) splits execution
at the resulting seek for any initial fuel.

| Theorem | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_next_tip` | 29,276,704 | 87,097,174 | 380,726 |
| `signer_next_tip` | 31,226,696 | 89,048,402 | 380,726 |

Both runs start at the loader and end at seek, before testing frame
514. The 389,340 signer mark witnesses still hold at this point.
The [third tip and its return](HT3LaunchFourth2752.md) continue
through frame 257 to the seek on frame 515.
