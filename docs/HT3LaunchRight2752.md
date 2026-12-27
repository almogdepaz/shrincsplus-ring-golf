# The first HT3 right tip

[HT3LaunchRight2752](../src/HT3LaunchRight2752.lean) starts from the
[loaded first parent](HT3Launch2752.md). `HT3.Launch.Loaded.right_tip`
derives all required fields from the installed frame snapshot and the
two scans. The first parent is frame 256, with STEP one and CUR zero.
It has capacity for another entry. Its LEFT field points to frame 512.
The low bit of STEP adds 64 bytes, selecting frame 513.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Parent seek and capacity test | 6 | 6 | 0 |
| Fresh draw and descent | 12 | 12 | 0 |
| Child seek and tip test | 6 | 6 | 0 |
| Tip request and first right record | 62 | 209 | 1 |
| Total from parent seek | 86 | 233 | 1 |

The first 24 instructions preserve memory. The tip PC is `0x1480` in
keygen and `0x5b40` in the signer. Frame 513 corresponds to leaf one.
Its triple pointer is `0x80048`, its header is `0x13100` and its first
nonce is zero.

[HT3LaunchRightStore2752](../src/HT3LaunchRightStore2752.lean) proves
`Loaded.right_entry`. The request uses the six data words and three
header contributions at the second leaf's addresses in the parent
state, and the packet word at `0x2008`. The same fixed HASH supplies
the reply. The first right record at `0x4bbcb8` contains the decoded
value, a zero label and a zero twin flag. Both scan pointers are at
the record. The next PC is `0x15b4` for keygen or `0x5c74` for the
signer. The next twin and partner scans remain separate.

[HT3LaunchRightLoaded2752](../src/HT3LaunchRightLoaded2752.lean)
starts from each loader. Both runs use exactly 380,725 HASH blocks.

| Theorem | Instruction bound | Cycle bound |
| --- | ---: | ---: |
| `keygen_right` | 29,276,563 | 87,096,886 |
| `loaded_signer_right` | 31,226,555 | 89,048,114 |

The signer still supplies all 389,340 [mark witnesses](LeafRetained.md)
through this record. The frame proof preserves every address outside
the packet and the new record during the segment from parent seek.
