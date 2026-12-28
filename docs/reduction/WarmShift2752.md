# Two inner digits for the last rear slot

For slot 11 at loads 17–28, use just **two** h digits per
(n,s) in the fresh high pass. Slot 10 at load 28 needs six.
These counts are independent of the eight isolated and
unrestricted caps used in each pass. This is an exact
change of basis for the single-slot computation.

## Why the basis is short

Write H for the variable with index h and P=32+6(q−1) for
the high pad. Set T=P+H. In either marked or unmarked line
an ordinary push has multiplier

    max(a,Pb) + bH = bT + (max(a,Pb)−Pb).

Use c,e in place of a,b for the marked line. A push on the
constant term uses max(a,12b)+bH directly. For n≥1 represent
the polynomial at a given marked count as a nonnegative sum

    Σ_t (A_t+B_t H) T^(n−1−t).

The first push builds the pair at t=0. On every subsequent
push the term bT leaves t unchanged and the remainder raises
t by one. No coefficient can become negative. At n=0 store
only the original constant. This is valid for the intermediate
Horner words as well, since the child weight acts by a scalar.

Let V be the smallest level with a positive ordinary remainder
in either line. In any path from positive residual r, each
ordinary push of level v consumes the full v while leaving
positive residual to be served by at least one deeper push.
A single edge clips at zero. A repeated edge takes at most
ceil(r/v) pushes, so only its last push can cross zero. Stops
can end the path earlier. Thus t ordinary remainder choices
require tV<r, including inside a Horner tail. In slot 11 the
only possible exception is v=508 at P≥128, and every relevant
root is smaller. Hence t=0. In slot 10 at load 28, V=124 and
the largest root is 372, giving t≤2.

At H=1, T=P+1≥1. The sum of stored coefficients at each degree
is at most the ordinary coefficient sum. The existing [digit
bound](WarmMenuBound2752.md) therefore still suffices. Use
reverse degree order, all q+1 marked counts and digit 2t or
2t+1 for A or B respectively. At load 28 slot 11 a plane
has 58 positions instead of 841. The ordinary root words
can be recovered by spreading each pair into a row of q+1
digits and multiplying by (P+2^bits)^(n−1−t) before addition.
The product has h≤n, so no column can wrap.

## Check and scope

Run `python3 -I -B docs/reduction/scripts/warm_shift_2752.py`
for the first applicable load or add `--all` for all 13 passes.
The [comparison](scripts/warm_shift_2752.py) expands every
root and compares the entire word with the [unrounded
calculation](scripts/warm_normal_2752.py). The change applies
before coefficientwise maxima. It does not by itself bound
memory for expansion, composition or a check that takes the
maximum across several slots.

All 104 roots matched, including all eight caps of each load-28
pass.
