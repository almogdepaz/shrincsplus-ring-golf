# The keygen scan moment at 2,752

This note covers the `cost` input of [KeyEvidence2752](KeyEvidence2752.md), row 9:

    𝔼 g, z ^ compBlocks (extend (table sk) ∅ g) (plan.tree sk) ≤ z ^ 395260,   z = blockRate BUDGET_KEYGEN = 2^(16/395263).

It gives the measurement, what the scan is, the distribution facts that have a closed form, the
moment against its allowance, and what a Lean proof still needs. Most of the math stage is
already in Lean as `Allowance.search_price` ([KeygenPrice2752](../KeygenPrice2752.md#full-ht3-sample)).
What is open is the comparison of the image's scan with that sample.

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

The test key (395,523) sits above the mean. A uniform bound such as `B₁ + B₂ ≤ 395260` is false,
but the moment holds by about five standard errors.

For a fixed `sk` and uniform `g`, the answers to distinct queries are iid uniform, so the law of
`N` does not depend on `sk`. Varying `sk` under one fixed hash samples that single law.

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

Every output is a fresh hash of a distinct query, so in the random-oracle model each level's
labels are iid uniform and independent of how the level below was matched. The modulus-one
joins are deterministic. With m = 1 every cross pair matches, so a join of two tips reaches
13 outputs after reading 4 + 4 entries. The randomness is all at positions 1 … 102.

## 2. Distribution

**No closed form for the whole scan.** The cost to deliver k entries at a join depends on the
child prefix lengths needed to collect k equal-label pairs, and these depths nest through seven
random levels. A product of per-level closed forms is too loose (see the stacking comparison in
[KeygenPrice2752](../KeygenPrice2752.md#grouping-the-all-match-levels): 9,283 against 7,300).

**The root does have a closed form.** With iid uniform labels modulo d = 2^19, after n complete
rounds there are n² cross pairs. The probability of no match is about `exp(−n²/d)`, a Rayleigh law
for the round count. The expected total root reads are about `sqrt(π d) = 1,283`; measured: 1,269.4.
Lean has a proved majorant: after n complete rounds the probability of still needing a read is at most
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
So the moment needs the scan mean to be at most `14,537 − 36.7 = 14,500.3`. The measured mean is
14,097.9.

The proved bound leaves 18 blocks, which is the comparison allowance in `Allowance.permit`
(`Search.Permit Search.prefixCost 18 numerator`). The true law leaves about 400. A tighter
certificate could recover part of that difference, if the comparison ever needs more than 18 blocks.

## 4. What a Lean proof needs

The counting and composition are proved for the independent sample:

* per round at the root, the no-match probability as a counting bound over label tables
  (`TopReadTail`, `RootRead.root_moment`);
* per join, `Paid.moment` / `TopAllowanceBound`: for every demand t, the expected z^(2s) over
  uniform residue lists is at most an affine line in the pair count, including the excess matches
  on the last read and the reduction modulo 56 (`TopChildRaw`, `TopAllowanceSample`);
* composition over the heap and the root (`TopAllowanceLayers`, `TopAllowanceRoot`), then
  `search_price`, `masked` (projection to the sample with exceptional draws zeroed) and `permit`.

`Local.allowance_budget` (`src/TopAllowanceBudget.lean`) turns these into
`s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ 2^16`. Its open inputs are the comparison with the
image:

1. `path : Local s b d sk` and `fits`: the keygen machine paths and cycle bound. On the
   KeyEvidence route the front and tails are now in Lean per branch (`Branch.launchAt0`, the
   `tailAt_of_*` lemmas); the middle is open.
2. `model : d.tree sk = Top.root scan sk`: the plan's tree is the Lean scan model.
3. `covers`, `split`, `x`, `sample`: the table covers the tree's footprint, the answer space
   splits into the sample and padding, and each site has fresh draws.
4. `usual`: on good draws, `Top.scanBlocks ≤ 18 + reads`. The image's lazy scan, including any
   switch to batch completion and the filtering of equal full values, costs at most the sample's
   reads plus 18.
5. `rare` and `cap`: off the good draws, an exceptional event (a site shortage, or two equal full
   values in one site) with probability at most `717/2^142 + 411/2^89`. The scan is then at most
   `412 + 18 + twoPass` (two passes over both child lists, 119,140).

`Search.tree_cost` gives the same table moment in the form of `KeyEvidence.cost`, which is the
input of `keyEvidenceOfCost`, under the same comparison hypotheses. Either way the open work is
items 2–5. No new probability estimate is needed.
