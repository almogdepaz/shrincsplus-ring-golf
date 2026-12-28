# Three-grid rows at uniform caps (estimate)

Estimate stage for the cap lemma of `byAverage` (`src/Uniform2754ChainThreeLabelFold.lean`).
This is untrusted Python arithmetic, made by
[`scripts/three_rows_estimate.py`](../../scripts/three_rows_estimate.py) (run from the repository
root: `python3 -I -B scripts/three_rows_estimate.py --md OUT.md`, about 10 s). Nothing here is a proof.

## What is computed

Row `i` of the `bound` premise of `byGrid` at `U := lift (liftShape W)`, for a cap `W` that is the
same number on every `(j, k, s, shape)`:

    overrun(W) = Σ over active (j,k) of max 0 (weight i k · n(n-1)(n-2) · W · S_jk − tripleCell i j k)
    budget     = reserveTicks i / 2^32 + Σ_k debit i k

with `n = i + 4` and `S_jk` the shape sum `inner` at `W = 1` (cost times eligibility over the 3 values
of `s` and the 510 shapes, positive shapes weighted by `n − 3`). The row holds iff overrun(W) ≤ budget.
All figures are in μG, the unit of the `three` target (1,870.230649).

Columns: (a) the row at `W = 1` (overrun total, and its ratio to the budget); (b) the largest uniform `W`
for which the row holds (exact, on the piecewise-linear overrun); (c) the three cells with the largest
share of the overrun at `W = 1`.

## Checks

- Self-checks in the script: the debits sum to 1.564343 μG (`pruneBudget`); each row of `tripleWord`
  sums to `tripleTicks` (`tripleWordSum`); Σ tripleCap + 2 ≤ 1,870.230649 (`tripleBudget`).
- Kernel, row 0 (28 Dec 2026, isolated build on `main` at d583003f03 with the
  `three_rows.py` modules for row 0 at W = 1): the 72 shape sums equal the kernel-checked literals,
  and `decide +kernel` proves the Python values exactly for ∑∑ G at W = 1, the budget, `weight 0 1` and
  `debit 0 1`. Rows 1 to 24 were not kernel-checked; they use the same code.

## Table

| row i | n | active cells | budget μG | overrun at W=1 μG | ratio | largest uniform W | log2 W | top cells at W=1 (j,k: share) |
|---|---|---|---|---|---|---|---|---|
| 0 | 4 | 72 | 0.000074 | 1.29429e+28 | 1.744e+32 | 6.77188e-33 | -106.86 | 24,0: 30%, 27,0: 12%, 26,0: 12% |
| 1 | 5 | 72 | 0.000625 | 1.01173e+29 | 1.619e+32 | 8.38005e-33 | -106.56 | 24,0: 38%, 24,1: 16%, 27,0: 8% |
| 2 | 6 | 72 | 0.003178 | 4.71204e+29 | 1.483e+32 | 1.01753e-32 | -106.28 | 24,0: 41%, 24,1: 19%, 27,0: 5% |
| 3 | 7 | 72 | 0.011786 | 1.54998e+30 | 1.315e+32 | 1.20037e-32 | -106.04 | 24,0: 42%, 24,1: 22%, 27,0: 4% |
| 4 | 8 | 72 | 0.035197 | 3.93081e+30 | 1.117e+32 | 1.5236e-32 | -105.69 | 24,0: 43%, 24,1: 24%, 22,0: 4% |
| 5 | 9 | 72 | 0.090115 | 8.09675e+30 | 8.985e+31 | 2.03961e-32 | -105.27 | 24,0: 42%, 24,1: 26%, 22,0: 4% |
| 6 | 10 | 72 | 0.201299 | 1.40681e+31 | 6.989e+31 | 2.85356e-32 | -104.79 | 24,0: 42%, 24,1: 28%, 22,0: 4% |
| 7 | 11 | 72 | 0.404563 | 2.11184e+31 | 5.22e+31 | 4.11319e-32 | -104.26 | 24,0: 41%, 24,1: 30%, 22,0: 4% |
| 8 | 12 | 72 | 0.734912 | 2.79411e+31 | 3.802e+31 | 6.00497e-32 | -103.72 | 24,0: 39%, 24,1: 32%, 22,0: 3% |
| 9 | 13 | 72 | 1.212652 | 3.30741e+31 | 2.727e+31 | 8.80045e-32 | -103.16 | 24,0: 38%, 24,1: 34%, 22,0: 3% |
| 10 | 14 | 72 | 1.772816 | 3.54763e+31 | 2.001e+31 | 1.27002e-31 | -102.63 | 24,0: 37%, 24,1: 36%, 22,0: 3% |
| 11 | 15 | 72 | 2.582833 | 3.47654e+31 | 1.346e+31 | 1.89847e-31 | -102.05 | 24,1: 39%, 24,0: 35%, 22,1: 3% |
| 12 | 16 | 72 | 3.331369 | 3.1191e+31 | 9.363e+30 | 2.76408e-31 | -101.51 | 24,1: 40%, 24,0: 34%, 22,1: 3% |
| 13 | 17 | 72 | 4.131209 | 2.59613e+31 | 6.284e+30 | 3.96073e-31 | -100.99 | 24,1: 42%, 24,0: 32%, 22,1: 3% |
| 14 | 18 | 72 | 4.822389 | 2.01821e+31 | 4.185e+30 | 5.7222e-31 | -100.46 | 24,1: 44%, 24,0: 31%, 22,1: 3% |
| 15 | 19 | 72 | 5.422108 | 1.4732e+31 | 2.717e+30 | 8.46549e-31 | -99.90 | 24,1: 46%, 24,0: 29%, 21,1: 4% |
| 16 | 20 | 72 | 5.805403 | 1.01422e+31 | 1.747e+30 | 1.26366e-30 | -99.32 | 24,1: 48%, 24,0: 27%, 21,1: 4% |
| 17 | 21 | 72 | 6.081396 | 6.63196e+30 | 1.091e+30 | 1.9356e-30 | -98.71 | 24,1: 50%, 24,0: 26%, 21,1: 4% |
| 18 | 22 | 72 | 5.755142 | 4.13807e+30 | 7.19e+29 | 2.82718e-30 | -98.16 | 24,1: 52%, 24,0: 24%, 21,1: 4% |
| 19 | 23 | 72 | 5.128785 | 2.43625e+30 | 4.75e+29 | 4.13004e-30 | -97.61 | 24,1: 54%, 24,0: 23%, 21,1: 4% |
| 20 | 24 | 72 | 4.648644 | 1.37454e+30 | 2.957e+29 | 6.36985e-30 | -96.99 | 24,1: 56%, 24,0: 21%, 24,2: 4% |
| 21 | 25 | 72 | 3.837651 | 7.5505e+29 | 1.967e+29 | 9.25475e-30 | -96.45 | 24,1: 57%, 24,0: 20%, 24,2: 4% |
| 22 | 26 | 72 | 3.073533 | 4.03858e+29 | 1.314e+29 | 1.33446e-29 | -95.92 | 24,1: 59%, 24,0: 19%, 24,2: 4% |
| 23 | 27 | 72 | 2.654034 | 2.07761e+29 | 7.828e+28 | 2.10875e-29 | -95.26 | 24,1: 61%, 24,0: 18%, 20,1: 4% |
| 24 | 28 | 72 | 2.800719 | 1.00878e+29 | 3.602e+28 | 3.92969e-29 | -94.36 | 24,1: 66%, 24,0: 17%, 24,2: 5% |

## Reading

- A uniform cap must be about 2^-107 at row 0, loosening to about 2^-94 at row 24. In other words the head-bit
  average of `gridSum` has to be below that for every eligible shape, or the cap must vary with
  `(j, k, s, shape)`.
- At `W = 1` the overrun is 10^28 to 10^31 μG. The booked cells `tripleCell` are negligible against
  `weight · n(n-1)(n-2) · S_jk` there, so the ranking in (c) is the ranking of `weight · S_jk`.
- Cell `j = 24` carries most of the overrun in every row: (24,0) at low census, (24,1) from row 11 up,
  the three widths of j = 24 together carry 42% of row 0, 65% of row 3, 76% of row 11 and 88% of row 24. Next come `j` = 27/26 at row 0, `j` = 22/21/20 in the middle rows,
  and (24,2) at high census. A non-uniform cap gains most by being tight at `j = 24`.
- Because the overrun is linear in `W` once every cell is past its booking, the largest uniform W is
  essentially (budget + Σ tripleCell) / Σ_jk weight · n(n-1)(n-2) · S_jk.
