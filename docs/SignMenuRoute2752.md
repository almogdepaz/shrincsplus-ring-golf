# Attached tree calls and the owner menu

[SignMenuRoute2752](../src/SignMenuRoute2752.lean) defines the boundary
between a lower tree and the path that follows it. The namespace is
`Alias29.U2752.Signer.Scan.Attached.Route`. A `Request` starts at the
first instruction of the tree and includes its link, shifted `treeIndex`,
cursor, and state base. A `Report` ends at the result PC after the
tree has restored its link.

The tree supplies the return status, state base and memory frame.
A selected pair also supplies x17 and x18, its trail, the reveal digits
and preservation of the cursor. The path code is responsible for
advancing that cursor. The digit bounds used by the menu refer to
the decoder bytes at 5120 and 5121, separate from the reveal digits.

The memory predicate `Keep A` includes the retry words, history,
saved counters and pointers, decoded fields and the caller's chosen
additional words `A`. The state after decode serves as the reference
for the decoded fields. The original scan serves as the reference for
the additional words and retry data.

## Starting an attached visit

[SignMenuRoutePath](../src/SignMenuRoutePath.lean) starts
`begin_requests` at `0x13c0`. The caller provides the live scan,
selected coordinate, paid state, saved HT3 child links and the high
memory frame back to the loaded signer. The proof uses the loaded
alphabet, degree caps, menu table and all seven path modulus rows.
The decoder subtracts one from six for each of the following tests
that succeeds.

* The column is below 960.
* The row is below 312.

This establishes the owner height directly. The same tests determine
the two variable path depths. No separate height, coordinate or
cursor-capacity assumptions are needed. The first request at
`0x4d18` follows the decoder and HT3 path in at most 5,833 ordinary
instructions and 6,058 cycles.

[SignMenuRouteFrame](../src/SignMenuRouteFrame.lean) derives the
path inputs from a selected pair and the retained data. An implementation
that stops just before the two return instructions can use
`Report.epilogue`. `Frame.handoff` keeps the original degree bytes,
coordinates, profile, retry data, bitmaps and any other designated
retained words across the path and reveal code. The next request uses
the new cursor, shift and link. The last successful branch reaches
the ring at `0x69cc`.

## Charges and retries

[SignMenuRoutePaid](../src/SignMenuRoutePaid.lean) asks for a
`Calls` proof for the three tree bodies with one fixed HASH answer
function and a budget per tree. The interval for each callback starts
at `treePC` and ends at `resultPC`, so it includes the return jump
exactly once. The post-return code performs no HASH.

* `traverse` starts with the HT2 request. `visit` also includes the
  selected prefix from `0x13c0`. Both accept a continuation for the
  ring and a postcondition for each retry layer.
* `to_ring` and `to_seek` specialize those continuations. The latter
  adds the exact image-based ring price at the decoded height, then
  performs the menu clear and tree setup.
* A result of zero routes through the appropriate history writer
  and retry logic. The projection `P` uses its existing stability
  proof over the caller's words `A`. At exhaustion the execution
  closes. A result of four takes the rejecting branch.

The three tree body contracts remain explicit. The proof checks
the surrounding caller code and discharges the inputs for the ring
and subsequent owner search.
