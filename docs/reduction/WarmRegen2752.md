# Reproducing the selected warm calculation

Run `python3 -I -B docs/reduction/scripts/warm_linked_2752.py`
from the repository root. The [check](scripts/warm_linked_2752.py)
needs no previous replay or local input tables. It reads the
alphabet and gap data from the checkout, reconstructs the menu
and moments and compares four generated Lean files byte for byte.
It also reads each source literal and divides off the 176-bit
digits, checking the shifts and both endpoint inequalities.

| Input or result | Calculation | Comparison |
|---|---|---|
| Menu | [Fees and caps](WarmMenuFields2752.md) | 86 levels and 12 roots |
| Front and rear | [Shared recursion](WarmMenu2752.md) | Two pairs of degree tables |
| Rank and moments | [Alphabet and differences](WarmDualInput2752.md) | 303 groups and 159 raw numerators |
| Late and debt | [Dual calculation](WarmDualCheck2752.md) | Two price tables |
| Rounding | [Digit extraction](WarmLinked2752.md) | 1092 entries |
| Direct component | [Interval](WarmInterval2752.md) | 42636 terms per endpoint |
| Restored scalar | [Source calculation](WarmSource2752.md) | Three slices per price |

The eight Lean source files for these probes, counting the
common lane kernel once, occupy 512642 bytes at this revision.
That is neither the closure size nor a per-component cost.
The inputs and recurrences overlap across components. The
Python reproduction does not build any Lean module or certify
the interpretation of the moment numerators.
