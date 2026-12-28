# Warm charge at cut 26 for 2,752 bytes

Use **1,062.629 µG jointly before the fee** if the ledger takes
thousandths. At full precision the paper bound is **1,062.628088447**.
Rounding the two inputs separately gives 958.920 + 103.714 = 1,062.634.
The final 0.123 occurs once. This is a bound for the guide after the
history repair. It does not identify an exact physical expectation.

## 1. What the two targets mean

All integers below count billionths of a µG. The candidate uses the same
guide, 28 loads, widths and cut as the warm subproblem. There is no
byte-count rescaling in the table field of [Receipt](../../src/Uniform2752Receipt.lean).
Let P be zero on loads 1 and 2 and the 26 witness ceilings of
[FourReceipt](Uniform2754WorkerThreeFourReceipt.md#direct-part) thereafter.

| Quantity | Amount |
|---|---:|
| P through load 9 | 6,334,534,243 |
| P from 10 through 28 | 952,579,650,540 |
| Direct sum | 958,914,184,783 |
| Excess over 951.624 | 7,290,184,783 |
| Room under 958.920 | 5,815,217 |

Thus use 958.920 for the direct witness argument. Nothing in that
addition excludes a cheaper policy, or proves the old 951.624 line.
On the unrepaired rate even 958.920 lacks the required comparison.
In particular an upper bound on a sum cannot establish either of
the two original separate bounds.

## 2. Which sources the proof uses

Use the repaired tree at 1ecf9bd5 with the three bridge files
Uniform2754ChainBandsPosted, Uniform2752ChainWarmFour and
Uniform2752Receipt from 94715326. This is a specification for one
rebuild. The [check](scripts/warm_charge_2752.py) compares the following
boundaries.

* Relative to midpoint fdc99f47, the entire src difference consists of
  the ten rate files matching a9c97f77, four new PhysicalInvoiceWarm
  modules and ChainRimQuote. In particular no WarmProof or
  RadiusProofJointShift source changed. The extra latePart guard in
  Quote agrees with 94715326. In regionPrice, failure solely because
  the card length exceeds q forces common + extra below that length.
  Feasibility then fails and the list price vanishes. This preserves
  the comparison to list prices even in the new zero case.
* The STREAMS manifest retains every previous hash and adds exactly
  33 import wrappers for widths 16, 32, 64 at loads 9–19. Their hashes
  can be reconstructed from the imports alone. Use the grouped streams
  with the repaired generator. Use the manifest inputs specified in
  generators/warm/README.md at 1ecf9bd5, including the replay grid.
  Do not silently substitute the different TraceFrame imports or the
  Fusion proof of finalPrice on 94715326.
* The three bridge files agree with 83e7a517. Their seven external
  direct imports are compared in the FourReceipt check. These are
  source checks, leaving the transitive rebuild open.

## 3. From physical histories to the posted table

Apply [the history argument](Uniform2754WorkerThreeWarm.md#physical-proof)
at onlyLate, before pricing any menus. The only changed true flags have
release s in 26–32 and radius r in {1,2,4}, excluding marked radius 4.
For a fixed target at age h and a fixed remaining suffix the preceding
h bits are in one residue class modulo 2049. After removing the suffix
factor the mass is bounded by

    M ceil(2^h / 2049) / (P₀ 2^h),

where P₀ is 1 if marked and r otherwise. The ceiling is at most
2^(h−9) for h ≥ 9. At age eight the only needed case is unmarked
radius 4, so P₀ = 4 and even 1/(4·256) suffices. For the age test,
the displacement is at most (r+1)2^h−1. Through age seven it is
at most 639, and through age eight for radius at most two it is at
most 767. For the signed frontier add at most 2^n−1 with n ≤ h,
giving 766 and 1022, both below alias separation 1024. The fixed
guard at 44 has age at least twelve. The demand and sibling tests
in the cited argument exclude the same short ages. Restricting a
history preserves all these upper bounds. Hence the Input comparison
and the signed Law comparison both allow 4/2048. The other branches
retain their old comparisons.

Now DrawPrecise uses Warm.basicWeight in the no-ticket branch, so
Temperature.selected supplies Current by reflexivity. The old branch
gives 8 against 4 on released 6 1 1 false. A post hoc change in the
last inequality would fail there.

For clarity, here are the numerical proof obligations behind P. For
3–8 use the six named small witnesses in FourReceipt. For q = 9–28
take the corresponding AnyQ load with its width basis and both
ValidTables schedules. The cap is 6, 7, 8, 9 on 9–11, 12–16, 17–23,
24–28 respectively. For fixed first nonzero mask m assign its least
set bit d. This partitions masks 1–15 without multiplicity. Keep every
second mask v including zero. For k = 0,…,q the row indices are

    0 ≤ s ≤ k, 0 ≤ p ≤ q−k, 0 ≤ y ≤ s+p,
    0 ≤ j ≤ k−s, 0 ≤ b ≤ min(25,q−k).

By AnySmall.chargeBound, on the compact choices the menu permit
(9–11) or sharedOk (12–28) majorizes the panel fee. Multiplication by
entireRead preserves order. Indeed loadedReadEq requires the packing
check totalBand < 2^1472 only when k+b ≤ cap and k+b+p ≤ q, exactly
the domain of bandsReady. debtReadEq uses s+p ≤ q and y ≤ s+p.
Padding the compact choices to the displayed box adds nonnegative
terms. Sum over v to get subtotal. At 9–11 use menu.totalEq to
identify the optimized sum. In every load suppliedEq identifies
the incoming stream. For the sole owning d each subtotal is covered
by its frozen value via the corresponding cash equality.

Thus if V is the sum of all frozen values for this q, the final
rational comparison in loadVia is

    B.rate V / 2^192 / 2^500 / denominatorAt(q)
      / (MenuDP.factor(q,0) MenuDP.factor(q,q)) ≤ P(q) / 10^9.

This is the entryRate normalization of InvoiceNat. The script checks
the coverage of all 15 Σ(q+1) = 5,850 cash declarations and the
final comparison calls. The actual equalities, schedule checks and
rational inequalities are numerical inputs from the named witnesses.
Counting their declarations does not verify the arithmetic in them.

Set delta(q−1) = (P(q) − groupedCapsNumerator(q−1))/10^9, retaining
both signs. The first three differences vanish. At load 3 use
loadThree, and above it cancellation gives exactly the witness for
groupedCaps + delta. The policy obtained by glue uses each local
choice at its own load. By covers and planLimit, summing bounds its
direct price, with loads 1 and 2 zero. This is
[direct_le_grouped](../../src/Uniform2752ChainWarmFour.lean). In the
same integer units its right side is

    931,674,851,055 + 27,239,333,728 = 958,914,184,783.

For the same guide use naturalChecked on naturalDeck gridUnit. Apply
measuredBound and joinedBound and the stage inequalities of
[Walk](Uniform2754WorkerThreeWalk.md), [Spill](Uniform2754WorkerThreeSpill.md),
[HighWalk](Uniform2754WorkerThreeHighWalk.md) and
[LastWalk](Uniform2754WorkerThreeLastWalk.md). The two initial loads
vanish. Summing the upward ceilings separately at each of 8 stages
and 3 widths gives, on loads 3–9, 10–12, 13–19 and 20–28,

    36,608,571 + 833,798,375 + 29,230,677,762 + 73,612,818,956
      = 103,713,903,664.

Use four_total_of_delta_at with selected, the signed sum above and
this terminal bound. Multiplying by 10^6 yields ReceiptCut.table
with F = 1,062.628088447. The split allowance totals 1,069.202906,
leaving **6.574817553 µG**. ReceiptCut.small adds the fee to give
**1,062.751088447 µG**. This use of terminal slack requires a joint
receipt. It cannot discharge a separate 951.624 hypothesis.

## Replay and limits

With the named commits present, run from the repository root

    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeFourReceipt.py
    python3 -I -B docs/reduction/scripts/warm_charge_2752.py

For the 624 stages append the two transcript paths in the order
given in [FourReceipt](Uniform2754WorkerThreeFourReceipt.md#replay).
The result is a paper reduction to the individual load certificates
and the terminal inequalities. The integrated kernel build and the
terminal certificates remain open.
