# The guarded all-mask row consumer

WarmConsumer2752.warm_row_bound uses natural functions L and D
as in [the coefficient calculation](WarmAll2752.md). Its row
evaluates the guarded fee on the front recursion and the
published pooled rear digits. It applies the ledger hot read
and the amount reader at all sixteen last masks. The booked
side consists of the twenty integer coefficients against L,D.

To connect the fee checks, exchange the r and a loops and
then the r and h loops. Terms at r>h have zero guard.
On the rest the front is the exact raised value by the
two front checks. The sums are now the definition of the
checked fee. Split p into four consecutive blocks of four
to access the digit comparison and substitute it in every
hot sum. The remaining comparison uses the all-mask payment
bound. All the sums have nonnegative terms.

The first mask, k, s, load and cap are fixed as before.
The statement has no whole-load claim. Interpretation of the
raw starting moments and the price of the supplied left bills
remain with the outer ledger.

## Reproduction

After [checking the common inputs](WarmRegen2752.md), run

    python3 -I -B docs/reduction/scripts/warm_consumer_2752.py

The [check](scripts/warm_consumer_2752.py) rebuilds sixteen
generated Lean files in memory and compares their bytes with
the checkout. It checks the full-mask book, all histograms,
ten quote files, the rear pool, fee words, contractions and
booked coefficients. It does not run Lean.

For the rear selection compare the [ten classes](WarmPool2752.md)
with AnyGenerated.rates at 1ecf9bd5. Enumerate the 16 by 12
domain before filtering. An ordinary mask requires n=0 and an
isolated mask allows all twelve n. Form the target with
AnyShare.shared, TraceLagSparse.capAt and OrderedRoster.blockLimit.
For each of the 2560 triples (j,b,v), compare the entire eligible
set after filtering by the pair key. Then read each stored
maximum and winner from the two separate packed words. Check
the indexed candidate and the maximum over all candidates
against that digit. This makes 8430 candidate comparisons
for 2810 digits. Both packed words must end at zero.
