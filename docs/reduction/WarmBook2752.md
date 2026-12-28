# Interpreting the last book for the selected ledger entry

Take q=28, cap=9, m=1, v=15, k=13 and s=4. The row of
AnySmall at 1ecf9bd5 then has p=0,…,15, y=0,…,4+p,
j=0,…,9 and b=0,…,15. This note handles the last-book
factors in LoopCash for these indices.

For mask 15 the four signs in WarmCore.orientation multiply
to one at 15 and zero elsewhere. Thus an arbitrary completion
outside bin 15 suffices for the check at this mask. Pack the
303 [histogram](WarmDualInput2752.md) entries in TraceCore
format with six 20-bit fields and an 11-bit frequency. The
first form in each row is zero. Every positive j therefore
gives a zero power factor, so a zero quote covers these entries.
At j=0 generate the 136 words for b through 15, h≤b. Supply
only the relevant 35-bit fields at offsets 15(b+1)+i. Use the
actual WarmCore.finalAt predicate with denominator
2025·(16·2025)^b·4096^b. The amount reader splits each field
into a 25-bit mantissa and a ten-bit shift. If rounding makes
the mantissa exactly 2^25, halve it and increase the shift
by one. This leaves the decoded amount unchanged.

For c below six take column c with a zero beyond b. For c=6
pool columns 6,…,b. The late price sums over h. The debt
price takes the maximum over h separately on each column
before pooling. Thus the two vectors are the Panel.bill sum
and pooled LoopCash.rightBill respectively. Check all 224
entries against the [dual literals](WarmDualCheck2752.md).
The quote coverage concerns this mask alone. The other bins
of the book and the other masks of the quote words are not
certified by this test.
