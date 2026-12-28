# The keygen scan moment at 2,752

This note covers the `cost` input of [KeyEvidence2752](KeyEvidence2752.md), row 9:

    𝔼 g, z ^ compBlocks (extend (table sk) ∅ g) (plan.tree sk) ≤ z ^ 395260,   z = blockRate BUDGET_KEYGEN = 2^(16/395263).

The independent sample has a proved price (`Allowance.search_price` in
[KeygenPrice2752](../KeygenPrice2752.md#full-ht3-sample)). Lean also compares the
`scanFull` model with that sample. [Section 4](#4-what-a-lean-proof-needs) lists the
machine hypotheses needed to apply this result to the image.

## Where 395,260 comes from

`BUDGET_KEYGEN = 395,263` (`src/ShrincsGolf/Parameters.lean`) is the contest's keygen budget: the
SLH-DSA (40, 5, 9, 16, 64) reference cost. Nothing in the design can change it. The three
root and finalization calls are paid on both tree outcomes, so the tree alone has
`395,263 − 3 = 395,260` ([Uniform2754WorkerThreeRetrySetup](Uniform2754WorkerThreeRetrySetup.md)).
The tree is the fixed leaf prefix of 380,723 blocks on every key (`Top2752Blocks`) plus the
scan, so the scan's allowance is

    E[z^scan] ≤ z^(395260 − 380723) = z^14537.

The proved accounting in [KeygenPrice2752](../KeygenPrice2752.md#from-the-sample-to-the-budget) is
`380,723 + 412 + 18 + 14,107 + 3 = 395,263`. Here 412 is the first draw at each tip, 18 the
comparison allowance and 14,107 the sample search price.

## Measurement

Driver: [scripts/KeygenScanMoment.py](scripts/KeygenScanMoment.py). It runs the keygen model of
`tools/check_keygen_image_2752.py`, which uses SHA-256 as the oracle and pins the test key at the
runner's 395,523 blocks. The keys are `Random(1000 + k).randbytes(32)` for k = 0 … 399. Run
`python3 docs/reduction/scripts/KeygenScanMoment.py --keys 400 --rows`; its output has sha256
`64d2b5756a669a604973bcc0c169952f0c6d1c97a14aa2af130c38c12f31fd4d`. All 400 keys finish the first pass, with no twins and no exhaustion.

| Quantity | Value |
|---|---:|
| total blocks N: min / max / mean | 389,465 / 399,151 / 394,823.9 |
| scan = N − 380,723 − 3: min / max / mean / sd | 8,739 / 18,425 / 14,097.9 / 1,615.8 |
| keys with N > 395,263 | 37.75 % |
| root reads (both sides): min / max / mean / sd | 18 / 3,278 / 1,269.4 / 662.6 |
| log_z E[z^scan] | 14,134.5 |
| allowance | 14,537 |
| E[z^scan] / z^14537 | 0.98877 (bootstrap 95 % CI 0.9843 – 0.9931) |
| slack | 402.5 blocks |

The test key uses 395,520 tree blocks, so a uniform bound of 395,260 is false.
Varying the key under one fixed hash gives an empirical check. The theorem fixes
the key and averages over a uniform table of answers.

## 1. What the scan is

The scan is a lazy merge over a heap of 411 joins (positions 1 … 411) above 412 tips (positions
412 … 823). The code is in `scan` in `tools/check_keygen_image_2752.py` and the
[HT3 heap](../../src/Uniform2752TopScan.lean).

* **Tips.** Each tip offers up to 5 entries (nonces 0 … 4). Each entry is one one-block call
  over the tip's endpoint triple. The first entry of every tip is charged in the fixed part (the
  412).
* **Joins.** A join at position j pulls entries from its children 2j and 2j+1 alternately,
  left first. It labels each entry by `(x mod 2^120) mod m_j`. Every new entry is paired with each
  earlier entry of the other side that has the same label. Each pair costs one one-block call,
  and its answer, reduced to 120 bits, is the join's next output entry. A join stops at its cap
  of outputs or when a child runs out.
* **Root.** Position 1 pulls from 2 and 3 alternately and stops at the first pair equal modulo
  m_1 = 2^19. It makes no call of its own: the three final calls follow.
* **Cost.** Every entry a parent pulls is one block, either a tip call or the join call that made
  it. So the scan cost is the total number of reads over all joins.

| Positions | m | cap of outputs |
|---|---:|---:|
| 1 | 524,288 | (first match) |
| 2–3 | 256 | 7,183 |
| 4–7 | 128 | 1,492 |
| 8–15 | 56 | 543 |
| 16–31 | 32 | 263 |
| 32–63 | 16 | 180 |
| 64–102 | 16 | 144 |
| 103–127 | 1 | 144 |
| 128–205 | 1 | 140 |
| 206–255 | 1 | 14 |
| 256–411 | 1 | 13 |

The sample uses independent uniform 120-bit values below the root. At the root
it stores just the 19-bit labels. The comparison supplies the other 101 bits
independently when it needs full values.
Reducing modulo 56 gives residues 0 through 7 one extra preimage each, since
`2^120 mod 56 = 8`. All other moduli in the table divide `2^120`. With m = 1
every cross pair matches, so two tips supply 13 pairs after 4 + 4 reads.

The image may repeat a query, in which case it gets the same answer. The comparison
in [Section 4](#4-what-a-lean-proof-needs) follows the first pass only up to its
stopping point on good draws. It charges a separate bound for shortages and ties.

## 2. Distribution

**No closed form for the whole scan.** The cost to deliver k entries at a join depends on the
child prefix lengths needed to collect k equal-label pairs, and these depths nest through seven
random levels. A product of per-level closed forms is too loose (see the stacking comparison in
[KeygenPrice2752](../KeygenPrice2752.md#grouping-the-all-match-levels): 9,283 against 7,300).

**The root has an exact tail formula.** In the sample, let R be the number of root reads
and d = 2^19. For r < 2 · 7183 let n = floor(r/2). Expose n labels on one side of the
independent tapes. If these occupy U distinct residues, all r − n labels
of the other side must miss those U residues to require another read. Thus

    Pr(R > r) = E[(1 − U/d)^(r−n)].

After n complete rounds the Rayleigh approximation gives `exp(−n²/d)` for this tail
and about `sqrt(π d) = 1,283` for the mean read count. The measurement gave 1,269.4.
Lean proves that after n complete rounds the probability of still needing a read is at most
`((d² + n²)/(d (d + n)))^n` (`TopReadTail`), and `RootRead.root_moment` proves E[z^s] ≤ z^1293.

**The root drives the spread.** Regressing the scan on the root reads gives a slope of 2.40 blocks per
root read, with a residual sd of 285. The root's sd of 662.6 accounts for 2.40 × 662.6 ≈ 1,590 of the
scan's 1,615.8. The lower joins add a nearly fixed amount plus a small spread.

**The tightest proved majorant** is the full-sample certificate, not a closed form.
`Allowance.search_price` (`src/TopAllowanceTree.lean`) proves

    E[z^(reads − 412)] ≤ 27,403,783,157,529,346,291 / 2^64 = z^14106.2,

so the proved E[z^reads] ≤ z^14518.2 in the independent model. At every join and every demand t, the
certificate checks piecewise lines in the pair count against the alternating scan law
(`TopAllowanceBound`, rows in `data/ht3-allowance.txt`). It sums the root tails over all 7,183 rounds.

## 3. The moment against the allowance

| | log_z E[z^scan] | against 14,537 |
|---|---:|---:|
| measured (400 keys) | 14,134.5 | 402.5 spare |
| proved sample bound (`search_price` + 412) | 14,518.2 | 18.8 spare |

**Convexity term.** The premium `log_z E[z^scan] − E[scan]` is 36.7 blocks, computed exactly from the
samples. The normal approximation `(ln 2 · λ · sd)² / (2 ln 2 · λ)`, with λ = 16/395263, gives 36.6.
At that measured premium the largest admissible mean would be `14,537 − 36.7 = 14,500.3`.
The measured mean is 14,097.9.

The proved bound leaves 18 whole blocks for the comparison in `Allowance.permit`
(`Search.Permit Search.prefixCost 18 numerator`). The measured margin of about 400
blocks plays no part in the proof.

## 4. What a Lean proof needs

Lean proves the following bounds for the independent sample.

* At the root a count of label tables bounds the no-match probability in each round
  (`TopReadTail`, `RootRead.root_moment`).
* At each join, `Paid.moment` and `TopAllowanceBound` bound the expected z^(2s) over
  the sample lists by an affine line in the pair count for each demand t. This includes
  excess matches on the last read and reduction modulo 56 (`TopChildRaw`, `TopAllowanceSample`).
* `TopAllowanceLayers` and `TopAllowanceRoot` compose the bounds over the heap and the
  root. This gives `search_price`, `masked` (projection to the sample with exceptional
  draws zeroed) and `permit`.

`Local.allowance_budget` in [TopAllowanceBudget](../../src/TopAllowanceBudget.lean)
takes a comparison as an input. For `Top.root scanFull sk`,
[`Keygen.keygen_budget`](../../src/Top2752ScanUsual.lean) supplies it as follows.

1. Use the tree footprint together with `Dscan` as the table domain.
   [`swapSplit`](../../src/Top2752ScanSwap.lean) splits the padded table.
   [`draws` and `sampleEquiv`](../../src/Top2752ScanOmega.lean) give the 411 site
   draws and the independent sample projection.
2. On draws with no shortage or tie at any site,
   [`firstPass_swap`](../../src/Top2752ScanFed.lean) gives a picked pair and
   the sample read count. No recovery is needed. This yields
   [`usual`](../../src/Top2752ScanUsual.lean), the bound `scanBlocks ≤ 18 + reads`.
3. A shortage or two equal full 120-bit values within one site is exceptional.
   Equality of residues alone does not count. The probability is at most
   `717/2^142 + 411/2^89` by [`exceptional_le`](../../src/KeygenSearchCharge.lean).
   [`scanFull_blocks`](../../src/Top2752ScanBlocks.lean) bounds the scan for
   every hash by `412 + 18 + twoPass`, with `twoPass = 119140`.

The remaining arguments to `Keygen.keygen_budget` are the machine path
`path : Local s b d sk`, the cycle bound `fits : b.bound < CYCLE_LIMIT` and
the model equation `d.tree sk = Top.root scanFull sk`. For the image's
narrowed pair, [`keygen_moment_of_tie`](../../src/Top2752KeygenTie.lean)
uses the mapped version. It takes a `Tie sk`, the step bound `hm` and
the cycle bound `fits` and concludes the keygen budget moment is at most `2^16`.

For the table moment in row 9, [`Search.tree_cost`](../../src/KeygenSearchBudget.lean)
takes the corresponding bounds on the tree cost, the masked price and the permit.
Instantiating that interface requires matching the plan and the table to the
comparison above.
