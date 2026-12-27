# Reverse order at the two owner root children

`SignOwnerSiblings` uses the same checked internal batch at both
children, in reverse heap order.

* `right_child` starts at the right child's full handler. It produces
  the compacted right list with pointer bounds and alignment, steps the
  frame cursor back from 0x1010c0 to 0x101080, and reaches seek in
  mode 1. It covers all three owner heights.
* `Siblings.last` treats the case where the left prefix has already
  reached LIMIT. It checks the four instructions from seek to full.
  The input for the left batch comes from the state before the right
  batch. The proof preserves the left frame, child metadata, pointer
  lists, HASH ports, original root and the new right list.
* `siblings` executes the two batches and the intervening seek to reach
  `Batch.Ready` at the root. The actual number of insertion blocks is
  at most the sum of the two output capacities.

The sibling theorem assumes both initial child inputs, the loaded
addresses for the left and right frames, separated allocations and a
saturated left prefix. Describing the left input with x4 set to
0x101080 only identifies which frame to inspect. The right batch
itself changes the cursor. When the left prefix still needs entries,
`right_child` still applies and the extra draws at seek require a
separate argument.
