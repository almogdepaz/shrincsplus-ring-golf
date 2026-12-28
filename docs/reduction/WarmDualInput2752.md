# Connecting the selected dual to the last alphabet and raw numerators

The [dual check](WarmDualCheck2752.md) has 303 histogram
entries and six rows of positive differences as inputs.
For the full mask the last alphabet has 315 distinct words
among 2025 positions. Group the distinct words by histogram
entry and supply multiplicities. Check their packed sum
against all 2025 entries of Alias29.Alphabet.last. Check the
group sizes and coefficient pairs against the histogram.
Every group has the specified total and the grand total is
2025, so eleven bits per multiplicity are sufficient.

Use each four-nibble word as an exponent in radix 2048.
Multiply the packed sum by four polynomials, one per nibble
i, with unit coefficients at exponents j·16^i for j=1,…,8.
No exponent digit overflows because each starting digit is
at most seven. Each final coefficient counts a subset of the
2025 positions. Reading at a threshold vector in {0,…,8}^4
counts exactly the words strictly below all four thresholds.

For a full-mask target w the first form is zero since no
other word of digit sum 12 can be strictly smaller in every
coordinate. Slot i has constant 16 times the count for
coordinate i alone and linear term 2^(1+i) times the count
for coordinates strictly after i. Set unused thresholds to
eight. Sum all slots for the first packed field and slots 2
and 3 for the second, retaining the dual radix 2^560.

Separately take the 159 nonnegative raw numerators for c<6,
c+h≤28 as input. For fixed c each step replaces neighbors
a,b by b−256a. After h steps the leading value is

    Σ_{i=0}^h choose(h,i) (−256)^(h−i) raw(c,i).

This follows by Pascal's identity. Sum the even and odd
powers separately, then use natural subtraction once to
take the positive part. The check compares all six reversed
rows including zero padding, and checks the last-channel
point mass. It leaves the generation of the raw numerators
open.
