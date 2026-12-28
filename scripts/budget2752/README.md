# 2,752 strict signing budget, lower trees

Scripts that price the three 2,752 lower trees ([Uniform2752Trees.lean](../../src/Uniform2752Trees.lean))
and evaluate the strict signing moment against 65,536. Run each with `python3 -I -B`.

* `shapes2752.py`: the three trees as shapes; leaf, join and read counts. `hard` = 2 × reads.
* `tables2752.py`: least child tables. Tip tables, `lev` cells for moduli 1, 8 and 16, and linear
  nodes from the upper hull of the grid. Offsets are optional: one shared offset (what
  `ChildRepair.Cert.linear` checks today) or per-line offsets as in the 2,753 repair. Needs
  `SEARCHCOST` pointing at a copy of `Alias29SearchCost.lean` (excluded corpus) for `tab2`–`tab4`.
* `root2752.py`: root bill and fee with the 2,752 strict row.
* `run2752.py none|line`: fees per tree.
* `strict2752.py`: the 2,753 NewStrictTariff step with 2,752 fees, SR, Q and hard. Reproduces the
  2,753 declared total 65,520.711.

Result (28 Dec, corrected): the strict budget closes at the 2,752 candidate (K = 5713).
| Fees (Low0 / Low1 / Low2) | Strict total | Spare |
|---|---:|---:|
| model rows, design2752b K5713 run (its own `sign: 3`) | 65,535.40 | 0.60 |
| PriceTables 46316 / 52761 / 47314 | 65,423.60 | 112.4 |
| least tables 46314 / 52758 / 47311 | 65,422.06 | 113.9 |
| least, per-line offsets 46131 / 52414 / 46932 | 65,246.74 | 289.3 |

All rows use the FS reserve 96 (dropping it gives about 18.6 more). ZR and the slot weights are
kept from 2,753; with 992 leaves the weights are the same. A first run with the 2,753
acceptance (K = 4379) gave 70,565, which is wrong for this candidate. See RECONCILE.md.

Validation on the committed 2,753 trees: `lev` cells reproduce raw1..raw3 of Low0 exactly.
Least fees are 39155 / 40911 / 37504 against committed 39163 / 40918 / 37511, and every node's
table is at or below the committed array. With per-line offsets they are 38978 / 40722 / 37305
against R3's 38985 / 40732 / 37312. Leaf tables use weight 1 / 2 / 2 (committed Table v 1 / v 2 / v 2).

## In Lean (28 Dec)

The three tree tables are proved, and the sheet built on them passes its check.

| Module | Content | Build peak | Wall |
|---|---|---:|---:|
| `Uniform2752LowTables0P1..P3` | `ht0` child tables, fee 46327 | 6.3 / 7.0 / 8.3 GB | 63 / 55 / 149 s |
| `Uniform2752LowTables1P1..P6` | `ht1` child tables, fee 52775 | 6.5 / 7.0 / 8.2 / 6.5 / 7.0 / 8.3 GB | 59 / 66 / 139 / 51 / 53 / 125 s |
| `Uniform2752LowTables2P1..P3` | `ht2` child tables, fee 47325 | 6.3 / 7.0 / 8.4 GB | 47 / 63 / 148 s |
| `Uniform2752StrictSheet` | `strict2752 : Sheet`, `strict2752_check`, `moment_eq`, `first_row`, `remaining` | 3.0 GB | 11 s |

* Tables: `emit2752.py TREE 0 OUT` writes main's `Cert` with no offsets (`Cert.linear`, `ks = []`, the
  `fits` fast path). Each linear node keeps 32 lines (`select`: geometric picks, then greedy
  where the subset envelope is worst against the full hull) and one row per index. A part ends at
  each linear node with `n >= 1000`, so each module stays under 10 GB. `childL`/`childR` give the
  `Table` of the root's children; `shape_eq` ties them to `Uniform2752.Trees.ht{0,1,2}`. The fees
  above are the root bills on these exact tables: +11 / +14 / +11 against PriceTables, from
  keeping 32 lines.
* Sheet: `sheet2752.py OUT` (run here) writes the sheet with K = 5713, the fees above, top fee
  14271 (design model, not yet proved) and owners from PriceTables. Moment 65,430.6013, spare
  105.4 calls of moment. `first_row`: the first row leaves 3,350,002 of BUDGET_SIGN 3,744,996.
  BUDGET_SIGN and the 6 / 512 of the step are unchanged at 2,752.
* Still assumed: the FS reserve 96 (it bounds the extra calls per visit; open until the 2,752 signer
  image's count is known), and ZR with the slot weights from 2,753.

Parked lever, if margin is ever needed: offsets. `Uniform2752ChildRepairLines` (`linearL`, `CertL`
with offset groups) and `Uniform2752FitsFast` (`fitsF`, an exact O(C) form of `fitsK`:
`fitsK_of_fitsF`) both build. With 16 groups per node the fees would be about 46169 / 52452 /
46967 on all hull lines, about +150 spare. Not done: those runs kept every hull line, and with
32 lines the gain has not been measured or built. Main's `fitsK` is too slow for the kernel at
C = 2430 (it recomputes `below` at every grid point); `fitsF` fixes that.
