# Strict sheet against the 2,752 design model

Model: private design branch `design2752b` (DESIGN_2752.md; run `out/CK_n992_s435_m9_14_K5713.json`,
K = 5713, T = 75723, `"sign": 3`). Its 16 charge rows, put through `strict2752.py`, give
65,535.40, i.e. 0.6 moment = 3 calls spare. The step is the same; the rows differ as below
(least tables with per-line offsets, minus model; moment change from that row alone):

| Row | Row change | Moment | Why |
|---|---:|---:|---|
| FS16 + owner 4 | +99 | +13.51 | strict reserve 96 (model 0) and owner fee +3 (PriceTables) |
| FS32 + owner 5 | +105 | +5.88 | reserve 96, owner fee +9 |
| FS64 + owner 6 | +102 | +0.19 | reserve 96, owner fee +6 |
| tree0 + Low0 | +415 | +80.63 | model fee 45716 is below every table on this shape (least 46314, with offsets 46131) |
| tree1 + Low1 | -1960 | -379.32 | the model ran a different HT1 shape (627/313/135/101/73/9/9) from Uniform2752Trees (627/344/140/81/69/9 + short branch) |
| tree2 + Low2 | -45 | -8.73 | same shape; model 46977, least 47311, with offsets 46932 |
| HT1 failure | -4416 | -0.29 | hard on the other HT1 shape |
| FS64 + hard3 | +96 | +0.00 | reserve |

Total 65,246.74, spare 289.3. Unchanged: the top row (fee 3 = 14271 at K = 5713), 154, the HT0/HT2
failure rows (hard 186716 / 202128), and the sibling rows. (Later: the top fee proved on the top
tree's tables is 14475, +204. The landed sheet, which has no offsets, uses it: moment 65,470.14,
spare 65.86. See README.md.)

The FS reserve is a hypothesis of the call accounting, not just margin. In private
Uniform2754Calls.lean:52-60 (`Visit.padded`, `Visit.repeat_le`), `success_le`, `stage_le`,
CallsGate:112, CallsPackets:57, CallsPrice:77 and CallsPrior:50 it bounds `extra`, the additional
calls per visit. How large it must be is set by the signer image's extra calls per visit, which is
not yet known at 2,752. It is worth 18.6 moment here.

The checklist's "353 calls spare" (CHECKLIST.md 3.3) was not found among the design2752b runs.
None of them records sign = 353.
