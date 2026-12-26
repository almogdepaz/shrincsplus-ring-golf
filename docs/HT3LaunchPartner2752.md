# First HT3 partner comparison

[HT3LaunchPartner2752](../src/HT3LaunchPartner2752.lean) follows the
[first right record](HT3LaunchRight2752.md) through the empty twin scan
and the return to frame 256. `HT3.Launch.Loaded.right_draw` derives
the draw state under the same fixed HASH as the first parent. The
right list starts at `0x4bbcb8` and STEP one selects its first record.
The partner cursor comes from the START field at frame 512.

[HT3LaunchCompare2752](../src/HT3LaunchCompare2752.lean) proves
`Loaded.first_partner` given that this START field reads `0x4bbb50`.
The first parent interface used here supplies END at that frame. The
separate START equality specifies the other half of the doubleword.

The range contains one partner. Both stored labels are zero, so the
first comparison succeeds. The code saves CUR as `0x4bbb70`, sets x17
to `0x4bbb50` and x18 to `0x4bbcb8`, and enters the matched-pair code at
seek offset 99 instructions. The paired HASH is still ahead.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| First parent through right insertion | 86 | 233 | 1 |
| Empty twin scan and parent reload | ≤ 14 | ≤ 14 | 0 |
| Partner range, label load, match and save | 19 | 19 | 0 |
| Total | ≤ 119 | ≤ 266 | 1 |

`FirstPair.keep` preserves every address at or above `0x4bbcd8`,
including the complete signer mark bank.

## The first parent table

[HT3LaunchTable2752](../src/HT3LaunchTable2752.lean) proves
`Loaded.first_table` with the same START premise as `first_partner`.
It supplies `TopHash.PairReady` and `HT3.Matched.Table w 0 1` at the
same endpoint. The input pointers are the two records just compared.
The installed frame at index 256 has equal START and END at
`0x48f450`. Its parent, frame 128, supplies modulus one. The next
32-byte entry ends below the signer mark bank at `0x830000`.

`PairKept` tracks the unchanged HASH registers and the memory from
`0x94008` through `0x96017`. The latter covers the parent modulus,
the list fields at frame 256 and its parent pointer. It ends just
before the updated STEP and CUR word. The stronger `right_draw_full`
and `pair_full` supply these facts along the actual execution.
