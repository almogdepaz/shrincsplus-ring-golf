# O3 · A finite sum and a two-byte page certificate

Approach and estimate for [the high loads](../../src/Uniform2754ChainLateProofDpDirectBound.lean)
at 2,752 bytes. Use the [four-date invoices](Uniform2754WorkerThreeLate.md#2-a-choice-of-invoices)
of the paper replay, including its smaller fourth-position charges. The old
generated pages reproduce the targets exactly and leave no compression margin.

## Remove the ceilings

Fix width u = 16·2^k and load n = i+1 in 7,…,28. Put L = 2^(38n−151).
For block b let T_b be the nonnegative linear map taking the next page Q to
the unrounded continuation in [advance](../../src/Uniform2754ChainLateProofSatRec.lean).
Its fine row is (low + high)/scale, its pool row high/scale, and T₁₀ = 0.
The subtraction in high removes a prefix of a nonnegative sum. The rows
depend on the block and the window, so replacing T_b by a common scalar
would lose information. Let w be the opening row with weights
binom(n,h)(u−1)^(n−h) on the initial windows. Write I_b for the invoices
(zero through block 7), and 1 for the all-ones page.

By [roundLE](../../src/Uniform2754ChainLateProofSatRowCheck.lean) the two
ceilings together round I_b + 12·1 + T_b Q up to a multiple of L.
This adds less than L. By positivity the exact opening V therefore satisfies

    V ≤ E = Σ_{b=0}^{10} w T₀ ⋯ T_{b−1} (I_b + (12+L)·1).

The empty product is identity. Only three summands contain invoices.
This is a closed form in the rates and invoices. Expanding paths individually
would still be costly.

## Certify the sum

Use a page P_b of multiples of L. Check each reachable row by clearing
the denominator in

    I_b + (12+L)·1 + T_b P_{b+1} ≤ P_b.

Multiplying by w T₀ ⋯ T_{b−1} and summing cancels the interiors, so E ≤ w P₀.
Generate P backwards by applying advance to the packed successor, dividing
by L, adding one and rounding that integer z up to eight significant bits.
Specifically let s = max(0, ⌈log₂ z⌉ − 8), m = ceil(z/2^s). Store
128s + m. The decoder in [the check](scripts/late_direct_closed.py)
handles m = 256 as a carry. Its output m·2^s lies in [z,129z/128].
The extra one pays for the affine allowance above. Only the row inequality
and the opening comparison need checking in Lean.

Enumerate nonzero successors from the roots in a fixed order using
`Sat.next`, deduplicate within each page, and share blocks 5–10 across
widths. This omits stored successor addresses. Missing successors with
positive weight must fail the check. The estimate counts page values only.

## Exact replay

Run `python3 -I -B docs/reduction/scripts/late_direct_closed.py` from the
root with C++17 and GMP. It reuses the paper replay's rates and integer
`advance`, checks the opening digest and 20V ≤ 19N in all 66 cells for
N = [directNumerator](../../data/Uniform2754LateDirect.csv), and prints
V/N, wP₀/N and the guaranteed slack (N − wP₀)·directFee(k,i,1) in ticks
as exact fractions. The minimum relative margins, rounded down, are
2.6005%, 2.4845% and 2.5662% at widths 16, 32 and 64 respectively,
all at i = 17. Thus [satDirect](../../src/Uniform2754ChainLateProofSatDirect.lean)
can use the original N in every cell. No change of target is required.

With separate tick ceilings, the high part costs at most 667,405,745.
Including the quoted low, projected and incomplete allowances gives

    667,405,745 + 16,334,585 + 89,609,654 + 384,789,314
      = 1,158,139,298 < 1,199,570,944 = 1,144 · 2²⁰.

The replay visited 2,087,544 entries with maximum code 28,585.
At four hex digits each this gives 8,350,176 characters (7.96 MiB),
for example in 22 data modules, one per load, plus a shared checker.
This is a payload estimate. Lean source overhead, rates, invoice proofs,
kernel time and peak memory remain unmeasured.
