# `ZR`, the slot weights and the acceptance of the 2,752 strict sheet

**Status: written on 28 Dec 2026 against `main` at `2597655749`, corrected at `08b8773309`: sections 2 and 3 now point to `Uniform2752DigestStep`. It covers three inputs that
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

## 2. Slot weights `wt`, `Z1`, `Z3`: proved for the Alias29 and 2,752 digests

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
`acceptance` (section 3).

**Where the Lean comes from:** `Uniform2752.DigestStep.width_law` is the instance for the 2,752 digest
(`Uniform2752.Digest`, same `Place` and `rawMass`), and it is proved. What is left is the image side:
the signer's decode must be `Uniform2752.Digest.pick`.

## 3. `acceptance` at K = 5713: proved

The sheet uses `acc2752 = 2^RAW * base * 255^12 * (Q2 * 5713) / 2^256`. **This is proved: it equals
the 2,752 digest's acceptance, `Uniform2752.DigestStep.acc_eq`.** (An earlier version of this page said
the law was open at K = 5713. That was wrong: the 2,752 draw was already on `main`.)

* [Uniform2752DigestLayout.lean](../../src/Uniform2752DigestLayout.lean) uses K = 5713 and the mark
  range T = 75723, with `K * T = 432,605,499 ≤ 12896 * 33546` (`dimensions`). The 2,754 range 98791 would
  not fit at 5713.
* [Uniform2752DigestCensus.lean](../../src/Uniform2752DigestCensus.lean): `law` gives
  `pr (selected mark P) = chance (mass P)`, `accepted` gives `acceptance`, and `acceptance_eq` gives the
  closed form with 5713.
* [Uniform2752DigestStep.lean](../../src/Uniform2752DigestStep.lean): `acc_eq` (above); `width_law` (the
  slot weights of section 2, now for the 2,752 digest); and `Plan.law`, the sheet's frame law
  `strict2752.Law`. See [DigestStep2752.md](DigestStep2752.md).

## Summary

| input | value in `strict2752` | status | asks of the 2,752 image |
|---|---|---|---|
| `zr` | `Alt131.ZR` | proved (`rate_le`) | nothing |
| `wt`, `z1`, `z3` | `Signing.wt`, `Alt131.Z1 Z3` | proved for the 2,752 digest (`DigestStep.width_law`) | the signer follows `Uniform2752.Digest.pick` (DigestStep2752.md, 3b) |
| `acc` | `acc2752` (K = 5713) | proved (`DigestStep.acc_eq`, from `Uniform2752DigestCensus`) | the same |
