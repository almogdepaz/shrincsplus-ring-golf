# scripts

## three_rows.py: kernel check of one row of the three-grid bound

`byGrid` (`src/Uniform2754ChainThreeGrid.lean`) takes, for each of the 25 rows
`i`, the premise

    bound i : ∑ j, ∑ k, overrun U i j k ≤ reserveTicks i / 2^32 + ∑ k, debit i k

`src/Uniform2754ChainThreeDecide.lean` restates the grid predicates in a form
the kernel can evaluate. `src/Uniform2754ChainThreeLabelFold.lean` folds the sum
over grant atoms to 510 label-free shapes and proves `shapeRow`: the row at
`U := lift (liftShape W)` follows from the same inequality for `shapeOverrun W`.
Here `W i j k s q` is a cap on shapes that depends on neither head bits nor labels.
`byAverage` in the same file has the matching form of the `cap` premise.

`three_rows.py` turns a caps file for one row into Lean modules whose last
theorem, `row`, is `bound i` at `U := lift (liftShape capsW)`.

    python3 -I -B scripts/three_rows.py CAPS.json OUTDIR [--cells-per-file N]
        [--tables] [--name PREFIX] [--no-bound] [--light]

Caps file:

    {"row": 0,
     "default": "1",
     "cells": {"4,1,0": ["1", "3/2", ...]}}

- `row` is `i`, 0 to 24; the census is `n = i + 4`.
- `default` is used wherever no list is given.
- Each list under `cells` holds 510 rationals for one `(j, k, s)`, indexed by
  `shapeIdx`: for `e = 0..3`, first the empty shape, then the marker `(i, x)`
  for `i = 0..8-e` and `x = 0..2^i/2`.

`--tables` forces table form even when every cap is the default (for timing).

Modules emitted, with `P` the prefix (default `Uniform2754ChainThreeRowR<i>`),
all in namespace `…Three.Grant.Project.Opening.P`:

| module | contents |
|---|---|
| `PTab<c>` | the cap tables, 3·N lists of 510 rationals per file (only in table form) |
| `PCaps` | `shapeIdx`, `capsW : ShapeCaps`, `inner` (the shape sum inside `shapeSubtotal`), `lit j k` (generator values of `inner capsW i j k`) |
| `PCell<c>` | for N active cells, `cell_j_k : inner capsW i ⟨j,_⟩ k _ = lit j k` by `decide +kernel` |
| `P` | `innerLit` (all cells), `overrunLit`, `rowValue : ∑∑ shapeOverrun capsW i j k = ∑∑ G j k`, then `rowCheck : ∑∑ G j k ≤ reserveTicks i/2^32 + ∑ debit i k` by `decide +kernel` and `row` via `shapeRow` |

Python computes only the shape sums. The kernel recomputes each one in its cell
theorem, so a wrong value fails the build; nothing Python computes is trusted.
`weight`, `tripleCell`, `reserveTicks` and `debit` are evaluated only by the
kernel, in `rowCheck`. With `--no-bound` the row module stops at `rowValue`; use
this for timing caps that do not satisfy the bound. A false `rowCheck` fails with
"`Decidable` instance did not reduce", the same message as a stuck instance.

Build the output like any module, with `tools/isobuild2.py` on a directory holding
the emitted files. Each file stays under 10 GB; peaks are listed below.

Measured 28 Dec 2026 at row 0 (n = 4), 8 cells per file, isolated build, one
module at a time, on a Mac shared with other jobs.

W = 1 in table form (`--tables --no-bound`):

| file | wall | peak RSS |
|---|---|---|
| `PTab<c>` (24 lists of 510) | 68–89 s | 7.5 GB |
| `PCaps` | 43 s | 7.3 GB |
| `PCell<c>` (8 cells) | 72–110 s | 8.6–8.7 GB |
| `P` (row, to `rowValue`) | 54 s | 7.7 GB |

That is 20 files in 32 minutes serial wall time, about 50 s of each file being
import loading (7.3 GB). At W = 1 the row is false: the kernel proves
`reserveTicks 0/2^32 + ∑ debit 0 k < ∑∑ G j k`.

W = 0 in constant form, with the bound: 11 files in 14 minutes, cells 39–70 s at
7.8 GB, row 21 s at 7.7 GB. `row` is proved with the standard axioms.

### Light mode (`--light`)

With `--light`, the table, caps and cell files import only
`src/Uniform2754ChainThreeRowCore.lean`, a copy of the shape sum on natural
coordinates with no imports at all (core `Rat`, `Nat`, `Int`, `List`). The caps are a
`ThreeRowCore.CapsL` function of `(j, k, s, e, m)`, and the cell theorems are
`innerL caps n j k = lit j k`, in namespace `ThreeRowCore.P`. The row module imports
`src/Uniform2754ChainThreeRowBridge.lean`. Its `innerEq` proves the core sum equal to
the sum inside `shapeSubtotal`, and `rowOfCore` turns the cell values and the
literal row check into the `byGrid` bound row at `U := lift (liftShape (capsOf caps))`.

Measured 28 Dec 2026 at row 0, W = 0 in table form, 24 cells per file:

| file | wall | peak RSS |
|---|---|---|
| `PTab<c>` (72 lists of 510) | 21–24 s | 1.1 GB |
| `PCaps` | 4 s | 0.44 GB |
| `PCell<c>` (24 cells) | 80–164 s | 2.9 GB |
| `P` (row, full imports) | 61 s | 7.6 GB |

That is 8 files in 12.5 minutes serial, with `row` proved. Only the row module carries
the 7 GB import floor. The cell files fit three at a time under 10 GB.
