# The two coefficients of the selected ledger read

Follow LoopCash and LoopPay at 1ecf9bd5 with prefix
Uniform2754ChainWarmProofTraceLagHorner. The component has
q=28, cap=9, k=13, s=4, m=1 and v=15. By the [last-book
calculation](WarmBook2752.md) only j=0 contributes. The two
multipliers still to be supplied by the ledger are

    L = leftBill 28 W 1 13 0
    D = leftBill 28 discarded 1 13 0.

Since k>cap, carriedRead reduces to L and no schedule lookup
occurs. For each p,y evaluate hotRead for c=0,…,6. Convert the
seven starting rows to Thermogram's 4096-bit layout. The base
word has the initial value at y in slot 28−y. Multiply by

    (2048 + 8·2^4096)^(24−p−c)

and extract slot 28−y, then shift by 11(c+4+p). The exponent
is nonnegative throughout. The generator checks the sum of all
coefficients at one to rule out carries and compares the result
with repeated applications of the SleepRates step.

Factor the fee scale p!·2048^(24−p) into each coefficient.
For L sum all b=0,…,15. Each summand uses the falling factorial
13↓4, payout(15,3,p), payout(15,2,b) and the sum over seven
channels of hotRead times the sum of Panel.bill over h.
For D require b+p≤15, replace payout(15,3,p) with
payout(15−b,3,p), and use the sum over i=0,…,b of
rightBill times hotRead at min(6,i). In particular the b+p
test applies only to D.

Compare both arrays entrywise with [the input to the interval
comparison](WarmLinked2752.md). This uses the ledger order of
summation, before pooling on the debt side. It checks 400
prices and leaves the two left multipliers symbolic. Upstream
identification of the seven initial rows remains separate.
