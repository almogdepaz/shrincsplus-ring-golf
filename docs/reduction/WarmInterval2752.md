# A direct interval for the selected price

The [source probe](WarmSource2752.md) computes two positive
subtotals. To check that its lane packing actually prices the
desired expression, expand the dot independently over p,a,h,r,i.
Set e=4+p−a+r, use the high flag when a or e exceeds 12, and
multiply the two fee entries by

    choose(h,r) · (e−4)↓r · G(p,i+h−r).

The ranges are p=0,…,15, a≤p, h≤a, r≤h and i≤e. There are
42636 terms per endpoint. All coefficients are nonnegative.
If the integer digit u is the upward rounding of x at shift d,
then max(0,u−1)·2^d ≤ x ≤ u·2^d by Euclidean division.
Thus replacing every digit by its two endpoints gives bounds
on the exact uncompressed expression.

Use shifts 1073, 1105 and 4077. The upper expressions agree
with the restored lane subtotals. The lower expressions are
positive and the gaps relative to the lower expressions are
less than 1.25·10^−15 and 1.50·10^−15 respectively. The direct
comparison does not use any no-carry assumption on the lane
multiplications. The hypothesis still needed on the input
side is the digitwise rounding agreement, including the
identification of the mathematical fee and dual arrays with
their selected entries. This check concerns a single load,
count, mask pair and s, not a complete direct subtotal.
