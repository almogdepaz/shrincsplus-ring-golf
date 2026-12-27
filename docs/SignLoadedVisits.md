# Charging loaded signer visits from the first parent

[SignLoadedVisits](../src/SignLoadedVisits.lean) specializes the
paid-loop comparison to the real 2,752-byte image. The theorem
`Alias29.U2752.Signer.Scan.VisitData.cost_from_seek` compares
the loaded signer with `PaidSign.count` for the same fixed answer
function, secret key and message, including truncated executions.

## Setup

The first 380,724 blocks cover all HT3 leaves and the first tip.
The remaining top-tree path begins with frame 256 current, x2 at
`0x18d0` and return link `0x1010`. It receives the invocation, the
exact interpreter prefix, the first record and all 389,340 retained
mark witnesses at that same cut. The setup allowance must also
cover the remaining path and the one-block seed query on success.

## Lower-tree charges

The image supplies the following bounds. Each row includes the
complete leaf builder, first tip and offer counter. The subsequent
search allowance for the corresponding layer is separate.

| Layer | Leaf blocks | First tip | Offer allowance | Total before search |
| --- | ---: | ---: | ---: | ---: |
| HT2 | 570,411 | 2 | 1,328,199 | 1,898,612 |
| HT1 | 917,683 | 2 | 1,090,041 | 2,007,726 |
| HT0 | 570,411 | 1 | 898,520 | 1,468,932 |
| All three | 2,058,505 | 5 | 3,316,760 | 5,375,270 |

`Searches.runs` instantiates the leaf executions at the reached
requests. Each search receives the actual leaf run and the
initial tip result. `lower_total` gives the allowance above plus
the three searches. The admission HASH adds one further block.

## Remaining hypotheses

The unit skip fee, allowance for setup and path from the first HT3
parent to a correct tree return are still required. `SearchTasks`
requires lower searches, agreement on reachable retries and enough
credit on paths that actually reach the ring. The caller chooses where the continuation begins.

| Owner cut | Height 4 | Height 5 | Height 6 |
| --- | ---: | ---: | ---: |
| First cold menu | 780,192 | 794,023 | 807,342 |
| Next seek after the first pair | 780,242 | 794,073 | 807,392 |

Both allowances include the ordinary ring rows. The second option
includes two cold menus and at most one parent HASH. Its continuation
gets the actual prefix cost, which can be below 99 blocks after the
ring, and the state reached on the matching or nonmatching branch.
Both cuts preserve all 722,181 offer slots. The funded plan still
has to supply the search between offers, agreement on owner retries
and continuation on a selected opening.

The theorem compares block counts pointwise. It gives neither an
unconditional total for signing nor a cycle or average bound.
