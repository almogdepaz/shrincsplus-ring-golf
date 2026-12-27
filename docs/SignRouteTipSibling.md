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
The next tip query, later draws, declined offers and the leaf builder
remain separate obligations.
