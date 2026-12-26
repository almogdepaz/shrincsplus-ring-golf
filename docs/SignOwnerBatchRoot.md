# Equal root labels in the owner trees

`SignOwnerBatchRoot` composes the second-pass old-pair check with the
owner callback for heights four through six. The starting PC is 93
instructions after the matched label. Assumptions include root equality,
root and child descriptor spans, control and state registers, nonzero pass,
saved return link and HT0 count table. The two entry addresses need
to be valid only for a fresh pair with a positive offer count.

`OwnerOffer.Callback.equal_root` gives evaluated execution for any fixed
HASH answer function. The output records the exact block count and a
cycle bound up to 12,408. All cases preserve the original register
snapshot, state pointer and count table.

* A pair inside both first-pass prefixes resumes with memory unchanged
  and no query.
* An empty counter on a fresh pair returns zero to the owner caller in
  five additional instructions with memory unchanged and no query.
* A paid offer uses the original pair in the one-block HT0 packet. The
  result includes the decision, refusal word, decoded digits when drawn,
  counter debit and memory frame from `Done`. The decision applies
  directly to the state at the beginning of the old-pair check.

`Done.second` excludes the first-pass twin veto. A stop returns four,
an exhausted decline returns zero, a selection returns one and both
children, and a decline with remaining slots restores the packet position
and resumes the right scan. `Dispatch.next` gives the return or right-scan
contract for all branches. Establishing the inputs from tree construction
and proving the next loop iteration are separate obligations.

The same endpoint also satisfies `RingRows.Run`. `Dispatch.debit`
relates the actual 32-bit counter before and after dispatch, with no
wraparound. The remaining count plus the number of query blocks is the
original count. `Dispatch.frame` preserves every word outside the
callback work areas and packet position.
