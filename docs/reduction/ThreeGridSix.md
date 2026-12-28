# Row floors with the named B test

Apply [all six changes](ThreeGridChanges.md). After summing cells within each row, the forced lower exceeds the bookings on rows 1–7 by a combined **4249655829 ticks**, or 0.98945010 μG. Row 10 has a lower of 54.05348 μG against 60.98314 booked. Across the eleven rows the sum of the lower ticks is 124.53016 μG against 132.79766. No cross-row transfers, reserves or debits enter the positive excess column. These are necessary proof charges for this interface. An upper is still required to price a rebooking.

Run `python3 -I -B docs/reduction/scripts/three_grid_six.py` with the [word multiplier setup](ThreeGridMany.md). The script prints from row 10 down. All table entries below are ticks.

| Row | Directed lower | Booking | Positive excess |
|---:|---:|---:|---:|
|0|92604|306611|0|
|1|4024634|3713718|310916|
|2|50821155|42054716|8766439|
|3|357229275|295092691|62136584|
|4|1710917963|1447589339|263328624|
|5|6161437510|5398342250|763095260|
|6|17684878434|16237464196|1447414238|
|7|42044219273|40339615505|1704603768|
|8|85085542095|85831068489|0|
|9|149595881701|158845771173|0|
|10|232157940802|261920586116|0|
| Sum |534852985446|570361604804|4249655829|

## Calculation

Use the direct-only, zero-restart, no-extra family of [Row](ThreeGridRow.md) with q=i+4 original labels on row i. Use q−3 at initialization if sampling markers at zero, otherwise sample at the same boundary with denominator choose(q,3). Use the ordered role count q(q−1)(q−2), row weight and eligibility for the actual q. After inserting the carrier and removing the three named roles there are q−2 ordinary and carrier labels in the state. The word multiplier can still tabulate all powers through 14 before sampling and 11 afterwards.

At an aligned miss the first-step test is marks−early≥l, with l the number of named B assignments. All [forced records](ThreeGridForced.md) are early or empty. Thus only l=0 contributes to this lower calculation. Subtract the exact [named B coefficients](ThreeGridSecond.md) from the corresponding color coefficients **before** applying the minimum, then recompute every forward step. The restriction is vacuous at all unaligned misses. For a general upper the positive-l branches still require evaluation with the late-mark test.

Retain degrees through min(10,q+1) throughout, preserving the actual label count in the proof. All policy and BinBound arguments of Row still apply on the retained shapes. Each row floors once after summing its cells, then takes the positive part against its exact booking. The small rational reference check runs before the table calculation.
