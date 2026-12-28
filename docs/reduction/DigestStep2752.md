# From the 2,752 digest to the strict sheet's step

**Status: written on 28 Dec 2026 on `main` at `08b8773309`. Sections 1 and 2 are the math of
`Uniform2752DigestStep` ([src](../../src/Uniform2752DigestStep.lean)). Section 3 lists what that module
takes as hypotheses and which `main` modules address them.**

## 1. What is already proved for the 2,752 draw (K = 5713, T = 75723)

* Layout ([Uniform2752DigestLayout.lean](../../src/Uniform2752DigestLayout.lean)): an answer parses
  (`good`) when its combined quotient is below `K * T = 5713 * 75723 = 432,605,499 ≤ 12896 * 33546`.
  The token is `Fin 75723`, and `Place = S0 X` with the 2,754 route, ranks and rectangle.
* Census ([Uniform2752DigestCensus.lean](../../src/Uniform2752DigestCensus.lean)): `law` gives
  `pr (selected mark P) = chance (mass P)`, with `chance m = m * copies / 2^256` and
  `copies = 197 * 64 * 2^46 * 255^15 * 16773`. `accepted` gives `acceptance`, and `acceptance_eq` gives
  `2^81 * 39 * 135 * 255^15 * 16773 * 5713 / 2^256` (about 1.3205e-5). `last` and `suffix` are also here.
* Rates ([Uniform2752DigestRates.lean](../../src/Uniform2752DigestRates.lean)): `blocked_le` gives
  `pr (selected (blocked fs)) ≤ |fs| * lastMax`, with `lastMax = chance (2^18 * 813696)`. `reuse` is
  `chance (512 * 828)`, the most mass of one P1 suffix.

Against 2,754: the carry grid changes from `4379 × 98791` to `5713 × 75723`, and `copies` from 151
to 197. `Place` and `rawMass` do not change.

## 2. The three comparisons with the sheet's step

`Sheet.Law S draw j` ([Uniform2752TariffRerun.lean](../../src/Uniform2752TariffRerun.lean):96) has three fields:
`skip ≤ skipMass j`, `newCost w ≤ newBill w` and `oldCost ≤ oldBill j`. For `S = strict2752` these
read `skipMass j = 1 - acc + acc * j * 6/Z3`,
`newBill w u = acc * wt w * z w.row * fresh u` and
`oldBill j u = acc * (j * 6/Z3 * 6/Z1 / 512) * z 15 * reused u`, with `Z1 = 4992` and `Z3 = 2160`.
Below, every quantity is in units of `copies / 2^256`, so `acc = 2^18 * 29 * Z1 * Z3`.

1. **acc.** The sheet's `acc2752 = 2^RAW * base * 255^12 * (Q2 * 5713) / 2^256` equals `acceptance`.
   It is one natural-number identity (`const_fact` of DrawPCallsDraw with `29 * 197 = 5713`).
2. **skip.** A frame is skipped when the answer is not selected or its place is blocked, so
   `pr skip ≤ 1 - acc + j * lastMax`. Since `lastMax = 2^18 * 813696 ≤ 2^18 * 868608 = acc * 6/Z3`,
   this is at most `skipMass j`.
3. **fresh.** `width s = tier (rawMass s)` (CallsCensus). `mass (width = w) = npos w * numer w`
   (`width_mass`; the mass sum is the same expression), so
   `pr (selected (width = w)) = npos * numer * copies / 2^256 = acc * wt w`, exactly. The same bound
   holds for `fresh w`, which is a subset.
4. **old.** An old frame has its P1 suffix used by one of the `j` failures. Each suffix has
   `pr = chance (512 * multiplicity) ≤ reuse = 512 * 828`. Since `512 * 828 ≤ 512 * 1044 = acc * 36/(Z1 * Z3 * 512)`,
   `pr old ≤ j * reuse ≤ acc * (j * 6/Z3 * 6/Z1 / 512)`.

Then the frame law follows exactly as in `Uniform2754.Calls.Digest.Plan.law` (CallsCensus:313). Each
mode's expected cost is at most its probability times the per-attempt cost bound, and the bounds are
nonnegative at `Uq (j+1)` for `j < 26`. The slack in 2 and 4 is 6.7% and 26%, and is not used.

## 3. Hypotheses that remain, and where they are on `main`

`Plan.law` takes `Budget`: on a fresh frame of width `w`, the expected attempt cost at the next
level `u` is at most `z w.row * fresh u`, and on an old frame at most `z 15 * reused u`. These are
inputs, as at 2,754.

**(a) Per-attempt cost bounds for the 2,752 signer (the `Budget`).**
* At 2,754 they come from the Calls chain on `main`: the census's `start_le`/`repeat_le`/`assemble`
  (CallsCensus:356-428), fed by `Uniform2754CallsHypertree`, `CallsSigner`, `CallsRenew` and the
  charges in `Calls`, `CallsGate`, `CallsPrice`, `CallsPrior` and `CallsPackets` (`stage_le` with `extra ≤ reserve`).
  That is about 5.7k lines over the 2,754 `Signing` rows.
* The 2,752 work on `main` is the give-up and fresh-visit route: `Uniform2752FreshVisitAvg2`,
  `Uniform2752FreshFromQuotes`/`FreshFromQuotes2`, `Uniform2752FreshScan` (`pointwise_of_*`,
  `fresh_of_*`, `paid_of_quotes`), and `Uniform2752RetrySetupPrice`. Those prove the retry average and
  the paid chain against `FreshRetry.ceiling`. They are not stated as `Budget` against the
  `strict2752` rows. **Open:** a 2,752 owner-visit charge in the `stage_le` form at the `strict2752`
  rows. It needs the FS reserve bound of [FSReserve2752.md](FSReserve2752.md).

**(b) The signer image agreeing with the layout.**
* On `main`: `Alias29DigestGateWords` (the four HASH words are the layout's limbs: `v_nat`,
  `w_nat`, `z_nat`, `combine_nat`), `Alias29DigestGateSteps` (`parse`, `run`: the quotient gate read
  from the HASH buffer, and `Parsed.packet` under `good`), `Alias29DigestGateDispatch` (`dispatch`,
  `checked`: fall through on a matching packet against `Uniform2752.Digest.layout`), and
  `Alias29DigestGateCode`/`Init`.
* **Open,** as their headers say: computing the expected mark, and excluding positions from
  the failure history, in the signer code. Together these make the signer's choice equal to
  `Uniform2752.Digest.select mark fs` for the `mark` and `fs` of the run. Also open: the composition into
  one statement that the image's frame is `Plan.frame` for some `Plan`.
