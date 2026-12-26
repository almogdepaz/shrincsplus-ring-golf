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
