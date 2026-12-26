# Tracing the complete scan decision

[SignHistoryTrace](../src/SignHistoryTrace.lean) composes the
[traced digest gate](../src/SignGateTrace.lean) with both history tests
from [SignHistoryPath](../src/SignHistoryPath.lean). The result is
`Scan.Live.tscan` for an arbitrary fixed hash and any live invariant
that implies `Records`.

The trace is the singleton query `SaltWire.index entry h i`. It uses one
compression. The result `Scanned` follows `Digest.select`, including
the case where a token matches and the history already blocks the place.

| Decision | Ordinary cycles at most | Destination |
|---|---:|---|
| Token miss | 103 + 2 | Next scan or `0x136c` |
| Token match, blocked | 103 + 1 + 137 + 7 | Next scan or `0x136c` |
| Token match, admitted | 103 + 1 + 137 | Paid entry at `0x13c0` |

The first 103 cycles bound `101 + ticks a`. A match jumps to the
coordinate call. On a history hit the final seven instructions reload
the constants and test the advanced counter. A continuing skip extends
the tape and leaves the history and paid counter unchanged. A terminal
skip stops before the three-instruction failure tail. The traced segment
does not cross a halt.

## A scan allowance including history

[SignImagePlan2752](../src/SignImagePlan2752.lean) proves the scan
arithmetic for the ordinary token-miss route. A history rejection also
costs a scan slot without taking a paid slot. The bounds here allow
248 ordinary cycles on any route through the decision. `Plan.withHistory`
reserves 250 per scan, leaving two for prefix accounting. It keeps the
other prices unchanged.

`Plan.history_room` adds exactly 130 ordinary cycles per salt to the
plan. For 2²⁵ salts and 26 paid visits this gives at most 63,829,990,818
cycles, below 2³⁶, under the same hypotheses on the finish reserve and
attempt prices. The 130 extra cycles are the increase from 120 to 250.
The one-block query charge already appears in both plans.

The signer still needs execution proofs for the chosen setup, paid
visit and finish prices. This calculation gives no bound on their
compression moment. Check with `lake build +SignHistoryTrace`.
