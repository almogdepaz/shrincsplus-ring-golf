# Signer fixed triples at the first owner seek

[SignHeadRoute](../src/SignHeadRoute.lean) proves
`Signer.Scan.Attached.Route.to_seek_head` for a paid visit at
PC `0x13c0`. On arrival at owner search it returns the original
`AttachedEntry`, the path and salt records and a `HeadTrail` on
the same execution. It retains the usual earlier retry alternative
and the allowance of three tree calls plus the 44-row ring price.

## Which words survive

The [selected call](../src/SignSaltPath.lean) supplies the actual
tree result, path frame, handoff and an additional caller frame.
[HeadCalls](../src/SignHeadStages.lean) asks for the three lower
tree bodies to preserve the first triple and the range
`[0x70480,0x70d80)` on a selected return, in addition to the path.
It does not require those frames on a miss or stop.

The handoff can write its own nonce, both carry words and its
revealed marks. [HeadTrail.after0 through after3](../src/SignHeadCells.lean)
show which later writes each earlier value survives. The enlarged
[ring frame](../src/SignRingToMenu.lean) retains the whole salt
triple ending at `0x70018` and the later fields beginning at
`0x70480`. The intervening guard and ring sibling outputs remain
outside this part of the frame.

## What the packer reads

`HeadTrail.Blank` names the 16 words used as padding. Their
zero values are required at the decoded state, before the HT3
opening. They include the third salt word, two words for each of
five nonces and the high words of the opposite node and four carries.
The [handoffs](../src/SignHeadValues.lean) and
[three-word reads](../src/SignHeadExact.lean) give the following
values before any assumption that a packer input is in range.

| Field | Value |
|---|---|
| 0 | The issuing scan's 92-bit nonce |
| 134–137 | The nonces of the selected leaves in HT0 through HT3 order |
| 138 | Both unused words are zero. The owner opening still supplies the nonce. |
| 139 | The opposite pair of words from the decoded state |
| 140–143 | The first sibling labels divided by 54,398, 55,563, 55,713 and 55,304 respectively |

The path walks run in the reverse order of these fields. The
bounds for the sibling quotients and leaf nonces still depend on
the input records. Establishing the lower tree executions, the
initial blank words, the remaining marks and the owner opening
are separate obligations.
