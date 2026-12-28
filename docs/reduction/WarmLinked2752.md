# Discharging the selected rounding hypothesis

Use the [shared menu](WarmMenu2752.md) and [dual](WarmDualCheck2752.md)
calculations at their original precision. Before the final
upward shifts, take the two fee functions and one price function
as the input to the [direct comparison](WarmInterval2752.md).
The latter only reads 272 front digits, 420 rear digits and
200 price digits for each price choice. For these 1092 entries
compare the upward-rounded value to the extracted 176-bit
digit, without repacking the row. This avoids any premise about
carries between rounded entries. The two fees are common, so
their digit checks need only be evaluated once.

The resulting statements compare the unrounded direct expression
at this specific input with the restored packed charges. The raw
expressions here still use the packed single-slot recursions,
histogram bills and initial moment rows. Equivalence of those
inputs with the full security ledger and the sum across all
components are separate obligations.
