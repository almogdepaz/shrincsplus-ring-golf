# From the final owner child to the root scan

`SignOwnerRootCaller` connects `OwnerLoop.full` at the left child
to `Stores.OwnerOffer.Batch.Ready` at the owner root. It applies to all
three owner heights.

* `produced` converts a compacted child output into a readable range.
  Its proof follows reuse and insertion in the execution history.
  Every emitted pointer is eight-byte aligned, including pointers whose
  twin flags were refreshed. Surviving records lie inside the required
  owner allocation. The proof allows an empty output.
* `Last.start` follows the final frame decrement from 0x101080 to
  0x101040 and the branch to combine. It identifies the left range from
  OUT, USED and the actual survivors. The earlier right range is
  preserved across the intervening operations.
* `ready` executes the final child and provides the start state and
  zero or more insertion blocks in the composable run relation.
  `Last.control` carries x2, x3, the owner link, the HT0 count table
  and the 32-bit offer budget across that run.
* `from_child` also executes all remaining root offers through the owner
  return. Each fresh insertion consumes one block, with at most the
  output capacity many insertions. The offer blocks plus the remaining
  offer count equal the incoming count.

The caller supplies the existing internal-frame input at full, the
root address and child link, a record allocation between 0x104000 and
0x800000, and the already constructed right list above the left
allocation. The complete execution also uses the initial owner control
words and table. Establishing these inputs from the earlier traversal
and handling the owner result in the caller remain separate.

## Memory retained for the visit

`SignRunFrame` proves directly from checked ordinary stores and HASH
writes that `RingRows.Run` preserves every memory key outside the set
of aligned doublewords in the 16 MiB address space. This matters because
the interpreter models memory by a total function and visit projections
quantify over all its keys.

`SignOwnerRootFrame` combines this result with the two 32-bit halves of
each protected word. The resulting `Last.memory` covers the addresses
below the packet, between the packet and frame heap, and beyond the
active allocation. If the allocation ends by 0xff6000, `Last.frame`
preserves the whole visit projection, including both bitmaps, all count
tables, the saved path, retry words, decoded fields and the high payload.

## Joining the pending visit

`SignOwnerLastVisit` combines the final child and root scan with the
pending visit. `Transfer.of_last` proves the allocation bound used by
the memory frame from the child layout and available record space.
`VisitData.OwnerLoop.last_visit` carries the same visit context and
hash function through the internal insertions and all remaining offers.
The allowance is the output capacity plus the incoming offer count.
The existing `End` condition records either the actual retry continuation
or an accepted pair with the callback answer and child references.
The caller still supplies the live visit, the link for its height and
the final child's input state.
