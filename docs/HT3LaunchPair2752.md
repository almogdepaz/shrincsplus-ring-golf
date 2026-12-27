# From both loaders to the first HT3 match

[HT3LaunchPair2752](../src/HT3LaunchPair2752.lean) follows the
[first parent](HT3Launch2752.md) through the
[first right tip](HT3LaunchRight2752.md) and the partner check.
The namespace is `Alias29.U2752.HT3.Launch`.

`Loaded.at_match` recovers the original left START from
`FirstEntry.Parent.start`. The preceding END write changed only
the high half of that doubleword. This fixes the first partner at
`0x4bbb50`. The new right record is at `0x4bbcb8`. Both stored
labels are zero, so the comparison selects the pair and saves
`0x4bbb70` as the next cursor. This continuation from the first
parent costs at most 119 instructions, 266 cycles and one HASH.

| Execution | Steps at most | Cycles at most | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_first_pair` | 29,276,596 | 87,096,919 | 380,725 |
| `signer_first_pair` | 31,226,588 | 89,048,147 | 380,725 |

The interpreter equalities hold under any fixed answer function
and with any continuation fuel. The signer retains witnesses for
all 389,340 mark words through the cursor store. Execution stops
at the start of the matched-pair code, before hashing the parent.
The subsequent insertion and traversal remain separate.
