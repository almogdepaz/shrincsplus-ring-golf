# All last masks for the selected warm component

The consumer WarmAll2752.warm_row_bound takes two functions
L,D from naturals to naturals. Only their values at j=0,…,9
are used. For q=28, cap=9, m=1, k=13 and s=4, substitute

    L(j) = leftBill 28 W 1 13 j
    D(j) = leftBill 28 discarded 1 13 j.

As in the [single-mask ledger read](WarmRead2752.md), k>cap
removes the schedule test. The late term admits every p up to
15, the debt term requires p≤15−b. Every v=0,…,15 participates.
Use the [rear key](WarmPool2752.md) of v and j+b. Let A(h,i)
be WarmCore.amount at offset v(j+b+1)+i in the supplied
[quote word](WarmMasks2752.md) for j,b,h. The amount is zero
when the corresponding signed coefficient is nonpositive.

For each j,b,v and column i=0,…,j+b multiply the sum over h of
A(h,i) by R(15,key,min(6,i)) for late. For debt multiply the
maximum over h by R(15−b,key,min(6,i)). Here R is the exact
[fee contraction](WarmWeights2752.md). Distributing over i is
legitimate even in channel six, because the maximum has already
been taken separately at each i. Sum over i and v, multiply
by payout(15,2,b), sum over b=0,…,15 and multiply by (13−j)↓4.
This gives the two coefficients attached to L(j) and D(j).
Every step after the amount read uses nonnegative integers.
The twenty booked coefficients are exact in this form.
No division of the final row is needed.

The [generator](scripts/warm_all_2752.py) checks this grouping
by evaluating the b,p guard in the original order and by using
the contracted R values. It also checks the two contributions
at v=15 against the independent unrounded single-mask calculation.
The application still needs the historical mask and fee
identifications and the actual left bills. The row covers one
fixed first mask, k and s only.
