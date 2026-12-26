# Signer cost after the first parent insertion

`Signer.Scan.VisitData.cost_from_insert` compares the actual signer with the
paid loop for either owner continuation. It moves the remaining HT3 run
from the first seek to the first saved parent in mode zero at `0x5a84`.

The fixed oracle is the same throughout. The second tip and its parent
add two HASH calls, at most 170 steps and at most 464 cycles. The prefix
from the invocation now uses exactly 380,726 blocks and preserves all
389,340 mark witnesses. The setup allowance also pays one seed block.

The caller still has to bound the path back to `0x1010` from this insertion
and establish `Chosen` on success. The selected visits require the search
and retry conditions in `SearchTasks` at the chosen owner continuation.
This comparison does not establish those hypotheses or a numerical bound
for the whole signer.
