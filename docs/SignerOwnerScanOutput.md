# From the final owner child to the packed output

The results below live in
`Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch`.

[SignOwnerWinner](../src/SignOwnerWinner.lean) retains the candidate
at which the second pass returns x10 = 1. `finish_with_winner` iterates
the row scan, column scan and callback transitions until a return.
If the prefix has spent `k` offers, `Winner` gives its run, the two
entry pointers in x17 and x18, the run of the last callback and its
actual return state. The counter debit on selection is `k+1`.
Exhaustion and stopping remain separate outcomes.

[SignOwnerWinningFrame](../src/SignOwnerWinningFrame.lean) shows that
the final left child and the entire prefix preserve both selector
bytes, the path cursor, earlier traversal records, decoded row and
height, path tables and all 180 triples. The child's allocation
inequality suffices to separate its writes from the tables.

[SignOwnerScanReads](../src/SignOwnerScanReads.lean) and
[SignOwnerScanFields](../src/SignOwnerScanFields.lean) compare the
actual winner to `withPair s u`, which puts only the winning pointers
from `u` into the scan-entry state `s`. The HASH query agrees. Given
valid downward links in that earlier memory, both walks read the
same children and all 36 sibling values agree. Given the opening
links there, the head values agree as well, including the two menu
marks, nonce and 21 chain marks selected by the reply. `Reads.fields`
gives equality for the full list of 180 numeric fields.

[SignOwnerScanOutput](../src/SignOwnerScanOutput.lean) joins these
results to the [actual callback return](SignerOwnerReturned.md).
`Last.to_output` starts before the final left child and counts its
insertions separately from offers. In the selected branch, `Outputs`
can use either the winning state or scan-entry memory with the
winning pointers. It gives the typed signature, its source fields,
the 2,752 output bytes at address 80, decoding, and a successful run
from the start of the child with exactly `insertions + offers`
compressions. The zero-query suffix has the existing cycle bound of
`676 * ownerHeight + 80889`. The prefix cycle charge is existential.

The caller supplies the final child layout and control state, the
owner link, prior path records and header. Selection is conditional.
The output branch requires valid list and menu links for the winning
pair, bounded siblings, earlier zero padding and numeric ranges for
the head values used by the actual reply. No valid links or output
bounds are required of unsuccessful candidates.
