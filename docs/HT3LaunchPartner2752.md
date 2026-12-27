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
