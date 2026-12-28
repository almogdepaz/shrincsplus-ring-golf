# Three-grid caps: booked levels and the true side (estimate)

Status, 28 Dec 2026: **the true side is not computed; one of its two factor families is now exact.** This note records what blocks it and
what the booking implies. It is untrusted Python arithmetic from
[`scripts/three_rows_booked.py`](../../scripts/three_rows_booked.py), which builds on
[`scripts/three_rows_estimate.py`](../../scripts/three_rows_estimate.py); see
[ThreeGridRows.md](ThreeGridRows.md).

## What the cap bounds

The `cap` premise of `byAverage` (`src/Uniform2754ChainThreeLabelFold.lean`) bounds
`avg_r gridSum s hj (roles i) k p r (M i j k h s).table`. That is the full grid charge
(`src/Uniform2754ChainThreeGrid.lean`): `choicesAt` over the owner and lit bits, `localRows`
from `recordView` of every seed, `feeAt` through `Idle.debit`, `foldColumns`, and `closing`
through `binTable`, all priced by the Menu table and multiplied by `scalar n k`, which carries
`Load.unitCap k`. The value depends on the Menu, and no Menu is constructed on `main`.

The Menu-free quantity the grid has to cover is the event behind `historyFee`
(`src/Uniform2754ChainThreeUniform.lean`). `historySum` (`src/Uniform2754ChainThreeAtoms.lean`)
writes it as `Σ_p cost j s hj k p · [Holds j s hj g k r b p]`, and `uniformPrice` (the same
file as `historyFee`) prices it as `Load.unitCap k · avg_r avg_b physicalFee`, where
`physicalFee = historyFee · [suffix k (n+1) r j b]`. A cap at or above a per-atom charge must
lie above `unitCap k · P[Holds p ∧ suffix]`, after the head indicator is traded for the
`2^cut` factor as in `physicalAvg`.

## Why it is not sampled

`Load.unitCap k` is 2^73.60, 2^73.74 and 2^73.75 for k = 0, 1, 2. At the booked levels below,
the implied probability `P[Holds ∧ suffix]` is 2^-139 to 2^-190 per cell. Forcing the head
(`putHead`/`loaded`) removes at most the `cut` bits (at most 29) and the owner bits (at most
6). The rest (`First`, three `marker` conditions on the roles, `passesUntil` over the
`service` tests, `matchesExtra`, and `suffix`: `Event.valid` at every later step plus the
terminal `Guard`) is still near 2^-100 or rarer. Monte Carlo cannot resolve that. An estimate
needs exact or factored probabilities per step, the kind of floating-point search that produced
the booked caps (provenance: checklist 2.1.3; that program is not in the public tree).

## Booked levels per cell

For each active cell, `tripleCell i j k` is met by a cap that is uniform within the cell at
`level_jk = tripleCell i j k / (weight i k · n(n−1)(n−2) · S_jk)`. The table gives the
tightest and loosest cells, the spread between them, and the probability scale
`level / unitCap` that they imply. The uniform level is that of ThreeGridRows.md.

| row i | uniform log2 W | tightest cell (j,k): log2 level | loosest cell: log2 level | spread (octaves) | log2 P implied, tightest | log2 P implied, loosest |
|---|---|---|---|---|---|---|
| 0 | -106.86 | (27,2): -115.77 | (3,2): -79.45 | 36.3 | -189.5 | -153.2 |
| 1 | -106.56 | (24,1): -113.69 | (3,2): -81.92 | 31.8 | -187.4 | -155.7 |
| 2 | -106.28 | (24,1): -112.47 | (3,2): -83.81 | 28.7 | -186.2 | -157.6 |
| 3 | -106.04 | (24,2): -113.97 | (7,0): -83.96 | 30.0 | -187.7 | -157.6 |
| 4 | -105.69 | (24,2): -113.15 | (7,0): -82.64 | 30.5 | -186.9 | -156.2 |
| 5 | -105.27 | (24,2): -112.48 | (7,0): -81.48 | 31.0 | -186.2 | -155.1 |
| 6 | -104.79 | (24,2): -111.70 | (7,0): -80.40 | 31.3 | -185.4 | -154.0 |
| 7 | -104.26 | (24,2): -110.93 | (7,0): -79.42 | 31.5 | -184.7 | -153.0 |
| 8 | -103.72 | (24,2): -110.20 | (7,0): -78.49 | 31.7 | -184.0 | -152.1 |
| 9 | -103.16 | (24,2): -109.50 | (7,0): -77.61 | 31.9 | -183.3 | -151.2 |
| 10 | -102.63 | (24,2): -108.83 | (7,0): -76.76 | 32.1 | -182.6 | -150.4 |
| 11 | -102.05 | (24,2): -108.18 | (7,0): -75.92 | 32.3 | -181.9 | -149.5 |
| 12 | -101.51 | (24,2): -107.54 | (7,0): -75.10 | 32.4 | -181.3 | -148.7 |
| 13 | -100.99 | (24,2): -106.93 | (7,0): -74.31 | 32.6 | -180.7 | -147.9 |
| 14 | -100.46 | (24,2): -106.34 | (7,0): -73.55 | 32.8 | -180.1 | -147.1 |
| 15 | -99.90 | (24,2): -105.75 | (7,0): -72.81 | 32.9 | -179.5 | -146.4 |
| 16 | -99.32 | (24,2): -105.17 | (7,0): -72.07 | 33.1 | -178.9 | -145.7 |
| 17 | -98.71 | (24,2): -104.61 | (7,0): -71.33 | 33.3 | -178.4 | -144.9 |
| 18 | -98.16 | (24,2): -104.07 | (7,0): -70.58 | 33.5 | -177.8 | -144.2 |
| 19 | -97.61 | (24,2): -103.53 | (7,0): -69.80 | 33.7 | -177.3 | -143.4 |
| 20 | -96.99 | (24,2): -103.00 | (7,0): -68.98 | 34.0 | -176.8 | -142.6 |
| 21 | -96.45 | (24,2): -102.49 | (7,0): -68.15 | 34.3 | -176.2 | -141.7 |
| 22 | -95.92 | (24,2): -102.00 | (7,0): -67.21 | 34.8 | -175.7 | -140.8 |
| 23 | -95.26 | (24,2): -101.45 | (7,0): -66.27 | 35.2 | -175.2 | -139.9 |
| 24 | -94.36 | (24,2): -100.94 | (7,0): -65.30 | 35.6 | -174.7 | -138.9 |

Reading: the booking is far from uniform (29 to 36 octaves between the tightest and loosest cell of a row). The
tightest cells are j = 24 and 27 at width 2 or 1. The loosest are the earliest dates
(j = 3 at row 0, j = 7 above). A cap lemma should follow the booking per cell, not one
number per row. No cell was compared with a true value.

## Stop coefficients, exact (option b)

[`scripts/three_stop_coefficients.py`](../../scripts/three_stop_coefficients.py) ports the
stop-mode marker coefficients of the direct search (`coefficients` in pair_second_join.py,
in the stop mode of Uniform2754ChainRepairPhysicalCarrier.py, with shapes from jointcover.py
and marks from deep_shapes.py) to exact Fractions. `--check` repeats the source's numpy
arithmetic beside it. All coefficients for m = 3..10, lag 0..3, minimum 0..5 agree exactly,
since every term is dyadic. The script needs no input files.

What it shows for the three-grid (m = 3):

* There are exactly 3 complete first covers of size 3, with generation lists (0,1,1),
  (1,1,0) and (1,1,1). This matches the `early()` assertion in Uniform2754ChainWholeThree.py.
* The coefficient polynomial in the three reuse counts (i, j, l) has constant term 3 at
  minimum 0 (1 at minimum 1). Every reuse term is at most 13/512 ≈ 2^-5.3, for example
  `(1,0,0): 13/512` and `(1,1,1): 21/2^28` at lag 0.

So the marker-site factor is O(1) per cell. None of the 2^-139 to 2^-190 in the implied
`P[Holds ∧ suffix]` comes from the marker sites. It must come from the head (at most 2^-35
after forcing), the ordinary tests through the suffix, and the terminal guard, that is,
from the rank law.

## Rank law: not ported

The per-window rank tables (`pack_rank_<b>.bin`, 2 × 16 × 79³ doubles each, written by
pack_rank.py through pack_rank.cpp) are not in the tree. Only `pack_rank_terminal.bin`
(79 × 79) is stored. Its entries are moment-generating values in the survivor and center
counts, not probabilities: `T[k,n]·n!` grows from 2^-22 to 2^145 over n = 1..28. They become
per-cell probabilities only after the contraction in pack_join (the C++ join with the
prefix recurrence). That contraction is the part of the pipeline that reads the missing
scratch trees. The generator of the per-window tables (pack_rank.py → multi_deep_split.py
→ multi_deep_two.py → multi_deep_block.py, plus decide.py/candidates.py) is local, but
porting it to Fractions and then composing it per cell is beyond this time box.

**Conclusion:** no cell has been compared with a true value. The stop coefficients are O(1)
(at most 3), so they cannot be the reason a cell would exceed its booked level. The open item is the rank-law composition per (j, k, s, shape).
