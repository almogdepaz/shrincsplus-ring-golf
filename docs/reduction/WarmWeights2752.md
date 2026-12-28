# Contracting the price and fee arrays over all last masks

Use the [exact fee table](WarmAllFee2752.md) F(k,p,y) where
k here denotes the rear class 0,…,9. For payout limit n≤15
and channel c≤6 define

    R(n,k,c) = Σ_{p=0}^n payout(n,3,p) p! 2048^(24−p)
                 Σ_{y=0}^{4+p} F(k,p,y) hotRead(p,y,c).

The inner products use [the ledger hot read](WarmRead2752.md).
These are 1120 nonnegative integers. The checker compares
each against the corresponding literal before any use in
the final sum. The Python calculation evaluates the hot
polynomial by repeated neighbor steps. Lean uses the public
4096-bit packing convention. The contractions require neither
division nor additional rounding beyond the original payouts.

For the fixed count 13 the late term uses n=15 because its
p range is independent of b. Debt uses n=15−b to implement
the guard 13+b+p≤28. Both payout parameters are independent
of y, so multiplying by the price first or by the fee first
gives the same sum. The common falling factorial (13−j)↓4
is applied after this contraction.
