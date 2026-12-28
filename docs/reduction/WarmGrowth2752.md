# An integer menu growth certificate

Use the [uniform digit bound](WarmMenuBound2752.md) with
an integer budget k in units of 1/1024. For P=2^32 and B=2^b,
b=19 in front or 21 in back, maintain at Horner stage j

    1024 x ≤ k (P B)^n P^j

for the sum x of degree-n coefficients. Start with k=1024
at the unit. For a level of mass M as in the uniform bound,
given the lower budget l, choose

    k = ceil(l B / (B−M)).

Only the checks l≤k and l B+k M≤k B are needed in the proof.
The [script](scripts/warm_growth_2752.py) finds front budgets
9816, 5582, 3173, 1803 and rear budgets 7956 and 16211 for
radii two and four respectively. All are strictly below 16384.
A missing slot can only decrease the required budget since
each update is increasing and dominates its input.

For a repeated level, x at degree n+1 from the lower level
is multiplied by w≤P^j. The Horner tail y at degree n and
stage j+1 contributes at most M y. Their combined bound is

    (l B + k M) (P B)^n P^(j+1).

This gives the invariant. With n=0 as the target degree the
push term vanishes and l≤k suffices. For a single action use
the bound on each lower residual at degree n. Sum the masses
of the eligible levels before using their sum ≤B. For the
front anchor use the same two-term inequality at stage zero
with M=1026, the far child budget in the second term and
k chosen to satisfy the combined comparison. This version
allows distinct near, far and output budgets. Finally
n+j≤D and k<16384 imply x<2^((32+b)D+4).
