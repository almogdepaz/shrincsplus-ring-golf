# Lower tree root pairs in the second pass

`SignRouteBatchRoot` connects the equal-label case of the root pair scan
to the parent offer in HT0, HT1 and HT2. The proof starts at instruction
93 relative to the matched label. It assumes a root frame, readable root
and child descriptors, the lower control address and two valid list entries.

* `LowerCall.equal_root` executes the old-pair test. An old pair returns
  to the right loop at offset 85. A fresh pair reaches the actual parent
  offer with a `Candidate`. Both outcomes preserve all memory, including
  the count tables, the offer slot counter and the saved link.
* `LowerCall.equal_stop` supplies the `Stop` argument of the search loop
  for a fresh pair. A selectable pair with slots remaining must already
  have a child trail. `Trail.test` transfers the links and the two root
  pointers across the test.

The proof uses the exact 8, 14 or 15 ordinary instructions established by
`OwnerBatch.root_pair`. It starts after the label comparison and does not
include a proof of the preceding tree construction.

## Continuation and slot accounting

`SignRouteBatchAct` uses the second-pass flag in x7. On the fresh
branch `LowerCall.equal_continue` supplies an execution with zero query
blocks before `Stop`, preserves the environment and establishes what
`Again` means for the right scan. The callback restores the packet
position from the saved word at 0xb2008.

`LowerCall.equal_act` additionally takes the environment and a fixed
HASH answer function. The callback either ends the request with the
caller’s result contract, or resumes the right loop after exactly one
query with one fewer slot. An old pair resumes at the same instruction
with no query and an unchanged slot count. In both continuations
`Right.heap` preserves the row data outside the callback spill area,
and `Right.snapshot` preserves both pointers and the scan cursors.
The caller still supplies the child trail of any fresh pair with a
nonzero offer count and the search from one iteration to the next.
