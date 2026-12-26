# Charging a paid visit through the first owner call

[SignVisitLower](../src/SignVisitLower.lean) and
[SignVisitOwner](../src/SignVisitOwner.lean) work in
`Alias29.U2752.Signer.Scan.VisitData` on the 2,752-byte signing image.
They use the same fixed answer function for the scan, lower trees,
ring and owner menu.

## Lower calls

`Work` supplies two allowances for each of HT2, HT1 and HT0, one for
the leaves and one for search after the first tip. Search excludes
callback HASHes. `Work.price` reads the other charges from the image
proofs. The three offer counters contribute 1,328,199, 1,090,041 and
898,520 blocks, respectively. The first tips add five more blocks in
total. The resulting upper bound is `w.total + 3316765`. This is a
bound even if a call returns early.

`Runs.bodies` takes the leaf execution and a search proof at each
actual lower request. It supplies the count tables from the retained
state and uses the existing callback loop to obtain the return code
and report.

## Successful calls and remaining work

When all three lower calls select a pair, `owner` uses the reached
ring state. It runs the ordinary rows, clears the menu, descends to
the first owner and calls the cold menu. The corresponding block
allowances include 49 for that call.

| Height | Ring through first owner |
| ---: | ---: |
| 4 | 780,192 |
| 5 | 794,023 |
| 6 | 807,342 |

The credit passed to `Finish` subtracts the actual prefix cost,
including the ring and first menu. The continuation gets a path from
the paying state and the same selected tree, saved data and counts.
A retry before the ring needs only the retry postcondition.

`cost_of_tasks` applies the resulting bound to the loaded signer.
It assumes the setup execution and allowance, the unit skip fee and
`Tasks` at each selected visit. These tasks include the leaf and
search executions, funding the relevant branches, matching the
retry decision and finishing from the first owner call. The result
is a pointwise comparison with the paid-loop count. A numerical
bound on the complete signer still needs those tasks and a bound on
that count.
