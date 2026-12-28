# Uniform digit bounds for menu evaluation at 2,752

The two raw menu evaluations through degree D need only
**51D+4 bits in front and 53D+4 bits in back**, including
the intermediate Horner steps if the degree cut below is used.
This gives 1432 and 1488 bits at D=28. At D=15 in front and
D=19 in back it gives 769 and 1011 bits. These fit the 896
and 1024 bits of the selected component. This bound concerns
raw values before the 42-bit-per-missing-degree raise.
The [generator check](scripts/warm_menu_bound_2752.py) uses
rational arithmetic. It needs no list of policy choices.

## A factor for each level

Write P=2^32. Let B be 2^19 for a front or early slot and
2^21 for a rear slot. For fee (a,b,c,d) at level v put

    M_v = max(a,194b)+b+max(c,194d)+d
    F_v = B/(B−M_v).

Every pad is at most 194, including the fresh case. A push
raises degree by one and increases the sum of coefficients at
that degree by a factor at most M_v. Within one slot the sum
of all M_v is at most B and each is strictly less than B for
both radii. These are direct checks on the menu fields.

Suppose the terminal suffix at degree n has coefficient sum at
most C(PB)^n. For a state with available levels through h the
bound is

    C (PB)^n ∏_{v≤h} F_v.

Induct first on the number of levels, then on residual.
A terminal or impossible state satisfies the claim. For a
single push the rounded scalar ceil(P·min(v,r)/r) is at most
P. Each child has smaller residual. After normalizing, the
sum of multipliers is at most Σ M_v/B ≤ 1. For the repeated
push action the child no longer has level h. The weight
ceil(P^m/m!) is at most P^m, including m=0. The normalized
sum is at most the geometric series with ratio M_h/B.
Its sum F_h pays exactly for adding this level. This works
for every action selection.

At Horner stage j the term indexed m≥j has already received
m−j pushes. The same argument, summing over m−j, gives the
displayed bound times P^j. Keep only n≤D−j before scaling
each child, since j pushes are still required. Then
(PB)^n P^j ≤ (PB)^D. All partial sums are nonnegative.
For the degree-zero pad correction, the uncorrected ordinary
push also obeys the same bound.

## Composition

Start at C=1. Apply each slot directly to the existing suffix.
For early slots this is multiplication by the slot polynomial,
by linearity. In the rear it accounts for the fresh push as
explained in the suffix calculation. The product of all four
rear level products is below 15.755 for each radius. Every
subproduct costs at most as much. In front, multiply the early
factors for i>d by the near factor plus 1026/B times the far
factor, for d=0,…,3. Here 1026 is the coefficient sum for
the extra push and the extra P is absorbed by the degree rise.
The result is below 9.548. The generator checks both full
products are less than 16, which supplies the four guard bits.

These estimates apply separately to every candidate before a
coefficientwise maximum. The maximum preserves the individual
digit bound. Its sum over coefficients need not satisfy the
same bound, so take that maximum only after the products. For
each degree n the raise adds 42(D'−n) bits at load D'≥D.
Use 51n+4 or 53n+4 before this addition. For the later block
rounding and dot use [Warm round](WarmRound2752.md).
