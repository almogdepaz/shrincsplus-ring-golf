# `ZR`, the slot weights and the acceptance of the 2,752 strict sheet

**Status: written on 28 Dec 2026 against `main` at `2597655749`. It covers three inputs that
`Uniform2752.ChildRepair.strict2752` ([Uniform2752StrictSheet.lean](../../src/Uniform2752StrictSheet.lean)) takes
from 2,753/2,754 modules: `zr := Alt131.ZR`, `wt := Uniform2754.Signing.wt`, `z1 z3 := Alt131.Z1 Z3`, and
`acc := acc2752`. It says what each asks of the 2,752 image and where the Lean is. Nothing new is
proved here.**

## 1. `ZR`: already proved, no 2,752 input

`ZR = 1 + 29613885/10^13` ([Alt131.lean](../../src/Alt131.lean):12) is an upper bound on the rate of one
call, `rate BUDGET_SIGN = 2^(16/BUDGET_SIGN)`:

* `Alias29.Signing.rate_le : rate BUDGET_SIGN ≤ ZR` ([Alias29Powers.lean](../../src/Alias29Powers.lean):56);
* `OfferMoment.rate_le : blockRate BUDGET_SIGN ≤ Alt131.ZR` ([OfferMoment.lean](../../src/OfferMoment.lean):109).

It depends only on `BUDGET_SIGN = 3744996`, which the 2,752 candidate keeps
([Uniform2752PriceTables.lean](../../src/Uniform2752PriceTables.lean) `budgetSign`). It asks nothing of the image.

## 2. Slot weights `wt`, `Z1`, `Z3`: proved for the Alias29 digest

`wt i = npos i * numer i / (29 * Z)` ([Uniform2754Signing.lean](../../src/Uniform2754Signing.lean):43) is the share of
accepted digests whose owner has width class `i` (16, 32, 64). Here:

* `npos` counts the (HT1, HT3) leaf position pairs by deep/shallow class, from `N 1 = 992`, `deep 1 = 960`,
  `N 3 = 412`, `deep 3 = 312` (`Alt131.npos`, Alt131.lean:68-71);
* `numer = 745, 820, 828` is the raw multiplicity of a position in each class;
* `Z1 = 4992`, `Z3 = 2160` and `Z = 2^18 Z1 Z3` are the same counts weighted 5/6.

The weights are proved, not assumed, for the Alias29 digest layout:
`Uniform2754.Calls.Digest.width_mass` and `width_law`
([Uniform2754CallsCensus.lean](../../src/Uniform2754CallsCensus.lean):27, :65) give
`pr (selected mark (width = w)) = acceptance * wt (widthIndex w)` from `Alias29.rawMass`/`multiplicity`
on `Fin 992 × Fin 412`. `Signing.mass` checks that `wt 0 + wt 1 + wt 2 = 1`.

**What it asks of the 2,752 image:** the 2,752 signer must decode the message digest into the
same `Place` (`512 × 512 × 992 × 412`) with the same `rawMass`. That means the same HT1 and HT3
leaf counts and deep/shallow split, and the same per-position multiplicity. The candidate keeps 992
tips of which 960 deep, and 412 of which 312 deep
([CandidateWire2752.md](CandidateWire2752.md):61,
[SearchWindow2752.md](SearchWindow2752.md):93-94). The weights are independent of K: K enters only
`acceptance` (section 3). So `wt` carries over unchanged **if** the 2,752 digest decoder is the Alias29
one. This page did not check the decoder in the 2,752 signer image.

**Where the Lean would come from:** an instance of `width_law` for the 2,752 digest. If the 2,752 image
uses `Alias29.U2754.Digest` as it is, the existing theorem applies once the image's decode is shown to
be that `pick`. If the layout changes, rerun `width_mass` (a `decide +kernel` over the 3 classes) on the
new `rawMass`.

## 3. `acceptance` at K = 5713: restated in the sheet, open in the census

The sheet uses `acc2752 = 2^RAW * base * 255^12 * (Q2 * 5713) / 2^256`, the 2,754 formula
(`Signing.acceptance`, with 4379) at K = 5713. On `main`, the probability law
`Uniform2754.Calls.Digest.law` ([Uniform2754CallsDraw.lean](../../src/Uniform2754CallsDraw.lean):84,
`pr (selected mark P) = Signing.acceptance * mass P / denom`) is proved for 4379 only. The K-dependence
is in the mark range and `copies` of `Uniform2754DrawLayout` (`Signing.owner_fees`:
`4379 = 29 * 151 ∧ 4379 * 98791 ≤ 432609216`).

**What it asks:** a 2,752 `law` with 5713. 5713 = 29 * 197, so `denom = 29 * Z` still divides evenly.
The 2,754 mark range 98791 does not fit at K = 5713 (`5713 * 98791 = 564,392,983 > 432,609,216`). The
candidate's range is T = 75723, with `K * T = 432,605,499 ≤ 432,609,216`
([Uniform2752FinalPPoint2752.lean](../../src/Uniform2752FinalPPoint2752.lean):7,
[CandidateWire2752.md](CandidateWire2752.md):5). `acc2752` keeps Alt131's `Q2` and `RAW`. Whether those
match the 2,752 layout with T = 75723 is not checked here; that check belongs to the restated `law`.

**Where the Lean would come from:** a 2,752 copy of `Uniform2754DrawLayout` and
`Uniform2754CallsDraw.law` with the 2,752 mark range, giving `acceptance = acc2752`. Then `width_law`
follows unchanged from `width_mass`.

## Summary

| input | value in `strict2752` | status | asks of the 2,752 image |
|---|---|---|---|
| `zr` | `Alt131.ZR` | proved (`rate_le`) | nothing |
| `wt`, `z1`, `z3` | `Signing.wt`, `Alt131.Z1 Z3` | proved for the Alias29 digest (`width_law`) | the digest decodes to the Alias29 `Place` and `rawMass` |
| `acc` | `acc2752` (K = 5713) | the formula is restated; the law is not | a 2,752 draw layout and `law` at K = 5713 |
