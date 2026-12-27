# The partially filled left child of a lower root

The seven `SignRoutePrefix*` modules prove
`Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix.Input.finish`.
The result extends [the right-child bridge](SignRouteRightInput.md) on HT0, HT1
and HT2. All statements concern the existing signer image.

| Tree | Seek | Full | Left slots | Slots in each grandchild |
| --- | --- | --- | ---: | ---: |
| HT0 | `0x3954` | `0x3bd0` | 10,611 | 2,430 |
| HT1 | `0x4428` | `0x46e4` | 9,270 | 2,283 |
| HT2 | `0x4f2c` | `0x51e8` | 10,988 | 2,482 |

## Execution and progress

After the right list is filtered, x4 points to frame 2 and x7 is one.
`State.run` executes from seek to full. The frame's END advances by
32 bytes per insertion. STEP counts draws, and CUR identifies the
next partner to check for the current draw. The low bit of STEP swaps
the roles of frames 4 and 5. Their COMPLETE words delimit the records
available for drawing. Their USED words delimit the filtered pointer
lists consumed later.

* If END reaches LIMIT, four instructions reach full.
* If CUR is zero, the signer checks the sum of the two completed
  lengths. When STEP reaches that sum, the signer goes to full even
  if the left allocation still has room.
* Otherwise the signer clips the partner interval to the completed
  range and scans it. A saved CUR resumes this scan directly. An
  out-of-range draw or a row without a match increments STEP and
  clears CUR.
* A match writes the next cursor, orders the two pointers, executes
  the actual one-block HASH, stores the new record, updates any twin
  flags, advances END and returns to seek.

Every continuing iteration consumes either one remaining draw or
one remaining record slot. The same right output list survives the
walk. The saved return address, offer count, state base, count tables
and saved path projection also survive it.

## Charges

Let `C` be the left capacity and `G` the grandchild capacity.
Let `n` and `i` be the entering occupied length and STEP, and `T`
the sum of the two completed lengths. Natural subtraction floors at
zero. `Done` gives the actual number `k` of one-block HASH calls,
the final length `n+k ≤ C` and an ordinary-cycle bound of

```
26 + (4*G + 46)*(T-i) + (4*G + 113 + 7*C)*(C-n)
```

`State.draw` takes at most 26 cycles and `Draw.search` at most
`4*G + 20`. A hit adds at most `67 + 7*n` ordinary cycles at the
current occupancy, including the twin scan. The bound applies only
to the intervening seek loop.

## Connection to the return

`Input.finish` starts at the right child's full label. It runs both
list builders, the intervening prefix, the root comparisons and the
callbacks to the caller. The total block allowance is
`3*C - n + slots`, with `slots` read on entry to that right dispatch.
`child` obtains the start, COMPLETE and filtered list from an actual
`OwnerLoop.Batch` result.

The caller supplies the reached right dispatch and its registers,
the live lengths and lists, the 19 installed header words retained
since `LowerFrames.Ready`, and `Environment`. A nonzero CUR must be
at a slot boundary of the partner allocation, including its end,
with STEP still below the completed total. `PathsReady` requires the
surviving pairs to have the reveal links needed after execution.
Earlier descent, grandchild execution and the surviving-link proof
remain separate obligations.
