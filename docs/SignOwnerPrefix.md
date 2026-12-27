# Completing a partially filled owner prefix

The earlier `SignOwnerSiblings` proof hands the right child's filtered
list to the left child's seek. Its direct four-instruction path to full
requires the left prefix to have reached LIMIT. The modules here also
execute the intervening draws for a shorter prefix. They apply at owner
heights 4, 5 and 6 in the committed 2,752-byte signer.

## Execution

The results are in `Signer.Scan.Stores.OwnerOffer.Batch.Prefix` under
`Alias29.U2752`.

* `prepare` in `SignOwnerPrefixDraw` runs the capacity test and dispatch.
  A pending CUR resumes directly. A fresh cursor first compares STEP
  against the sum of the two completed child lengths. The bound here
  is 26 ordinary instructions.
* `SignOwnerPrefixRange` checks the address bounds for the chosen draw
  and the clipped partner end. Records have a 32-byte stride and
  doubleword alignment. For example, the two child starts 0x257db0 and
  0x2809e8 have different residues modulo 32. The bound permits a cursor
  beyond the clipped end and uses one record of headroom at COMPLETE.
* `turn` in `SignOwnerPrefixScan` scans in address order through the first
  equal label or exhaustion. It includes advancing when the draw is
  outside the completed prefix or when the partner range is empty.
  Only the STEP and CUR doubleword can change on this part.
* `Active.renew` in `SignOwnerPrefixState` carries the left frame, both
  child inputs, the right list, the root link and the HASH ports into
  the next iteration. The current record count may increase.
* `insert` in `SignOwnerPrefixInsert` executes the actual one-block HASH,
  stores the record and child links, checks twins, updates END and
  returns to seek in mode 1. It exposes the `OwnerMatched.Inserted`
  witness and bounds the cycle component of `OwnerLoop.Run` by
  `7*capacity + 67`. Evaluator charge adds 130 cycles per HASH block.
* `finish` in `SignOwnerPrefixFinish` terminates because either STEP advances
  or one remaining record slot is filled. The proof counts actual HASH
  blocks, proves one new record per block and supplies an evaluated
  execution with a cycle bound. `to_root` then executes the last
  batch and exposes `Batch.Ready` for the root scan.

## Inputs and accounting

`siblings` in `SignOwnerPrefixSiblings` starts at the right child's full
handler. `Both` specifies the two internal batch inputs, the actual
owner layout, the left STEP and CUR fields and the two grandchildren's
START and COMPLETE fields in the incoming state. CUR can be zero or a
saved record boundary. STEP is below 2²¹, the initial left count is at
most 9,667 and each grandchild's completed length is at most 2,319.
The sibling execution checks these fields again after the right
child runs. The right pointer list comes from that execution.

For initial left length `r`, the right batch costs at most 9,667
insertions. The left prefix can add at most `9667-r` records and its
final batch at most 9,667 more. The combined execution reaches the
root scan with at most `3*9667-r` HASH blocks. This bound ends before
owner offers.

## From partial prefixes to the owner return

`from_prefix` in `SignOwnerPrefixReturn` starts at the left seek with
`Active` and `Batch.Control`. It carries the caller's link, registers,
table and remaining offer counter through prefix completion. It then
executes the last batch, root search and callbacks. The result counts
prefix insertions, batch insertions and paid callbacks separately.

`SignOwnerPrefixCaller` starts one sibling earlier with `Both` and
`Batch.Control`. The theorem `Both.to_last` executes up to the final
left batch. It provides `Batch.Last`, `Batch.Control`, an unchanged
offer counter and `Saved` for the low region below 0x2000, the range
[0x2060, 0x101000) and all keys from 0xff6000 onward. For the right
batch it joins two protected 32-bit reads per aligned doubleword
and uses the execution trace for other keys.

`Both.returned` continues through the root scan and callbacks using
the same HASH function. It gives a return code of 0, 4 or 1 and an
exact debit of one offer counter unit per paid callback. The earlier
bound of `3*9667-r` covers internal insertions separately. Establishing
the sibling inputs from earlier traversal, charging that traversal
and constructing the output from a winning return remain separate
obligations.
