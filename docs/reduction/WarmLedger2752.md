# A natural-number consumer for the selected warm component

The entry point is WarmLedger2752.warm_row_bound. The two
natural arguments are the owner-side multipliers L and D
in [the ledger read](WarmRead2752.md). The bound holds for
all such multipliers. It needs neither schedule as an argument
because k=13 is above the cap 9.

## Reading the component

Use the TraceLagHorner modules at 1ecf9bd5. In AnySmall.row
retain m=1,v=15,k=13 and just the s=4 summand. The fee in
AnyShare.shared has n=0 for v=15 and representative 1 for
m=1. At 4+p≤12, both fee degrees are at most 12. The low
first key then selects only mask 1 with owner zero. Its
withheld count is zero even at k=13. Thus using k=13 for
every p agrees with countKey. For the other p the high
first key of cardinality one ranges over the four singleton
owners. At s=4 the rear key (0,4) selects only mask 15.
This accounts for the single low candidate, the four high
candidates, and the common choice of four rear dates in
[the menu calculation](WarmMenu2752.md). The factor in
raiseTicket is 1024·2^32, giving the shift 42 per missing
degree.

For the full last mask, only j=0 contributes by the
[last-book check](WarmBook2752.md). Distribute the remaining
sum into the two [price functions](WarmRead2752.md).
Distributing also removes the fee-zero shortcut, since
multiplication by zero contributes zero. In AnyPrice.fastFee
the guards are r≤h≤a≤p, h−r≤y and i=y−(h−r)≤e with
e=p−a+4+r. Change variables from y to i. For each fixed
p,a,h,r all i from 0 to e are admitted, since
i+h−r≤p+4−a+h≤p+4. Conversely every admitted y gives
exactly one such i. Reordering these finite sums and using
the factorial ratios gives the direct expression in
[the interval calculation](WarmInterval2752.md).

## Scope

The consumer uses the two price functions before pooling
on the debt side, and the exact selected fee entries before
rounding. The booked ticks are the two restored packed
subtotals multiplied by L and D. The entry point discharges
the comparison on this expanded component. The identification
above with the historical consumer is a paper argument.
Only the self-contained TraceCore reader is imported directly
from the old chain. A complete budget still needs the other
summands, the provenance of the raw moment numerators, and
the final charge comparison.
