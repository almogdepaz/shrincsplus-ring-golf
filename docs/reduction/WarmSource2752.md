# Binding one direct component to the generated schedule

The [source probe](../../src/WarmSource2752.lean) uses load 28,
count 13, m=1, v=15 and s=4 for all p and y. It tests the same
two linear coefficients as [Warm round](WarmRound2752.md), after
the maximum-minus-170 shifts. The three lane selections are

| Serial | Module k | Family | Rear lane before slicing | Local lane |
|---:|---:|---:|---:|---:|
| 4180 | 13 | 2 | 94 | 2 |
| 4183 | 13 | 3 | 44 | 44 |
| 4413 | 28 | 304 | 4 | 4 |

The high first key is cardinality one and the low first key is
mask one. Both are at index zero. The pooled rear key (0,4)
is at index four. For family 2 the descending s order places
s=4 at offset nine. For family 3 the increasing order puts it
at four, and the front degree shift is 13−t. In family 304
isolate the k=13 contribution by keeping p≤15. All other lanes
are zero. This tests both a shifted origin and an active prefix
which misses the selected lane at small t.

Run `python3 -I -B docs/reduction/scripts/warm_source_2752.py`
from the root and compare stdout with the module. The
[generator](scripts/warm_source_2752.py) uses the menu, rank,
moments and invoice calculations of Warm round. It compares
the direct uncompressed sum against the three packed products
using the derivative recurrence. The Lean probe expands that
recurrence by binomial coefficients instead and assembles the
reversed dual rows inside the kernel. For each theorem shift
the resulting integer left by 6255 to recover the rounded
coefficient. Each is above the exact coefficient with relative
excess below 5·10^−16.

The input literals are the raised and rounded menu entries and
the two rounded dual tables. Their agreement with the original
Lean producers, the left bills, other components, and final load
comparison remain separate obligations. Expanding the probe's
literal inputs over all components would exceed the artifact
budget. This test concerns the interface and arithmetic only.
