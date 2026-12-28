# The FS reserve 96 of the 2,752 strict sheet

**Status: written on 28 Dec 2026 against `main` at `2597655749`. It describes an open input of
`Uniform2752.ChildRepair.strict2752` ([Uniform2752StrictSheet.lean](../../src/Uniform2752StrictSheet.lean)).
Nothing here is proved: the page says what the number asks for and which Lean would supply it.**

## 1. Where 96 enters

The sheet's owner rows 1 to 3 are `FS w + 1 + fee (w.row + 3)` for widths `w = 16, 32, 64`, and
row 15 is `FS 64 + 1 + hard 3`, where

    FS w = build w + reserve,   reserve = 96

and `build w` is the closed count of the FS signature at width `w` (`Uniform2754.Signing.build`,
`sum over j in 2..45 of min (w * 2^(j+1)) 2049 * (cap j + 1)`). The 2,753 strict tariff uses the
same `reserve := 96` (private `Uniform2754ChainServiceNewStrictTariff`, line 17). The 2,754 sheet
used `reserve = 3508` (`Uniform2754.Signing.reserve`, [Uniform2754Signing.lean](../../src/Uniform2754Signing.lean):9).

Each call of reserve adds one call to rows 1, 2, 3 and 15. On the sheet's step that is about 0.19
of moment per call (`scripts/budget2752/sheet2752.py`, reserve varied):

| top fee | moment at 96 | spare | largest reserve that closes |
|---|---|---|---|
| 14271 (design model, in `strict2752`) | 65430.60 | 105.40 | 638 (65535.81) |
| 14475 (proved, `Uniform2752TopTablesRoot`) | 65470.14 | 65.86 | 435 (65535.97) |

## 2. What it asks of the 2,752 signer image

**On each owner visit, at width `w`, the signer makes at most `build w + 1 + work + 96` hash calls,
with `work` the visit's search work priced by `fee`. The 96 must cover every call the visit makes
beyond the FS build and the search, on success and on failure.**

This is the `extra` of the 2,754 call chain, which is on `main`:

* `Uniform2754.Calls.Visit.padded` ([Uniform2754Calls.lean](../../src/Uniform2754Calls.lean):53):
  `extra ≤ reserve → v.calls + extra ≤ overhead w + v.work`, with
  `overhead w = cost (fixed w) + reserve + 1` and `cost (fixed w) = build w.owners` (`links`, :43).
* `success_le` and `stage_le` (:78, :94) take `he : ∀ a, extra a ≤ reserve` and give the row `z w.row`
  charge; `Request.charge` (CallsGate:112), `Physical.charge` (CallsPackets:57),
  `Follows.charge` (CallsPrice:77) and `History.charge` (CallsPrior:50) pass `he` through.
* `VisitData.extra` with `within : ∀ t, extra t ≤ allowance` ([Uniform2754CallsSigner.lean](../../src/Uniform2754CallsSigner.lean):20-30),
  `allowance = reserve + 17` ([Uniform2754CallsSharp.lean](../../src/Uniform2754CallsSharp.lean):14). The `+17` is paid
  separately in `Sharp.caps` (:25-28), so only `reserve` is in the FS rows.

So the 2,752 question is the value of `extra` for the 2,752 signer: the calls of one owner visit
that are counted in neither `statefulVisit … .calls` (the FS build and the stopped search) nor
`work`. Candidates, from the 2,754 split: re-hashing the salt or digest on a retry, the visit's
setup and exit hashes, and any calls the 2,752 changes add (residue labels at non-power-of-two joins;
see [SearchWindow2752.md](SearchWindow2752.md) section 3). This page does not count them.

## 3. Where the Lean would come from

* **The bound.** A term of the 2,752 analogue of `VisitData` whose `within` field reads
  `extra t ≤ 96 + 17` (or with the `+17` restated for 2,752). On `main` the 2,752 signer route has
  its own `Alias29.U2752.Signer.Scan.VisitData` (namespaces in
  [SignHeadCalls.lean](../../src/SignHeadCalls.lean), [SignLoadedVisits.lean](../../src/SignLoadedVisits.lean)), with
  `Attached.Route` `HeadCalls`/`SaltCalls` and `req.extra`. No module on `main` proves a numeric bound on
  that `extra`, and no 2,752 module consumes `reserve` (grep of `src/Uniform2752*.lean` for
  `reserve`, `Signing.reserve` and `extra … ≤ … reserve`: none).
* **The link.** Then a 2,752 copy of `Uniform2754.Calls.links` with `reserve = 96` and the 2,752 rows
  (those of `strict2752`) closes the chain as `Visit.padded`/`success_le`/`stage_le` do for 2,754.
  `links` is a `decide +kernel` over the three widths, so this part is mechanical once the rows are fixed.
* **Fallback.** If the count comes out above 96, the reserve can rise to the limit in the table of
  section 1 (435 with the proved top fee) and the sheet still closes: one more `Sheet.check`, after
  rerunning `scripts/budget2752/sheet2752.py` with the new reserve.
