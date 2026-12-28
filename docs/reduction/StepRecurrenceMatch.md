# The 26-level `step` recurrence: script against Lean

**Status: compared line by line on 28 Dec. Every line of the script's recurrence matches the
Lean definitions. The regrouping and the hand-written literals are proved equal in
[Uniform2753StepRecurrenceMatch.lean](../../src/Uniform2753StepRecurrenceMatch.lean), with standard
axioms. Two things are missing in Lean, both on the strict sheet (see the end).** Checklist item
1.3a, sub-item "the 26-level `step` recurrence in the script compared line by line with the Lean".

## Sources

* Script: `Uniform2753R3Bills.py`, private repository, branch `bramcohen/w2-reduction`
  (092887ce6c), in the reduction folder. It is the checking script
  that [ChildRepairOffsets.md](ChildRepairOffsets.md) and the guard report (Follow-up 3) cite. Line
  numbers below are its own.
* Lean, unscreened sheet (on `main`):
  [Uniform2754ChainServiceNewTariff.lean](../../src/Uniform2754ChainServiceNewTariff.lean), with
  its retry induction in [Uniform2754ChainServiceNewRerun.lean](../../src/Uniform2754ChainServiceNewRerun.lean).
* Lean, screened (strict) sheet: `Uniform2754ChainServiceNewStrictTariff.lean` and
  `Uniform2753StrictBridge.lean`, in the same private directory and not on `main`. Except for
  its data lines, the strict tariff file is the NewTariff file word for word: `fee`, `ws` and `U`;
  `strictSR` for `newSR`; `strictRate` for `rate`. The line numbers are the same.
* Constants: [Uniform2754Signing.lean](../../src/Uniform2754Signing.lean),
  [Alt131.lean](../../src/Alt131.lean) and [Uniform2753Bridge.lean](../../src/Uniform2753Bridge.lean).

The child-repair modules (`Uniform2752ChildOffsets`, `Uniform2752FitsOffsets`,
`Uniform2752ChildRepairCheck`, `Uniform2752ChildRepairNode`) are about the script's `adjusted` and
`refine` (lines 236-283), the line check and the row amounts below a root. They do not enter
`step`. The recurrence reads the child tables only through the fees, which are already in the
`ws` rows.

## Table

| Script (line) | Lean (file:line) | Verdict |
|---|---|---|
| `zr = 1+29613885/10^13` (122) | `ZR`, Alt131:12 | MATCH (`literals`, `rfl`) |
| `acceptance = 2^81·39·135·255^15·(2^62//255^6)·4379 / 2^256` (123) | `acceptance`, Signing:10: `2^RAW·base·255^12·(Q2·4379)/2^256`, with `RAW = 81` (Alt131:25), `base = O1·O3·255³` (Alt131:73), `Q2 = 2^W2/255^6`, `W2 = 62` (Alt131:75, :27) | MATCH, regrouped (`literals`; also `Signing.mass`, Signing:61) |
| `wt = n·k/(29·4992·2160)` with `n = 960·312, 960·100+32·312, 32·100` and `k = 745, 820, 828` (124) | `wt i = npos i·numer i/(29·Z)`, Signing:43, :42; `Z = 2^18·Z1·Z3`, `npos`, Alt131:67-71 | MATCH, regrouped: the `2^18` cancels, `Z1 = 4992` and `Z3 = 2160` (`literals`) |
| `rate = 1/2^b + (q/10^7)^14`, with `b = 19, 23, 28, 34` and `q` parsed from `strictQ` (125) | `strictRate`, StrictBridge:14; unscreened `rate`, Bridge:23, with `B`, Alt131:21 | MATCH (`literals` for `B`; `rateS_newQ` for the unscreened sheet) |
| `s0..s3 = SR/10^10`, `SR` parsed from `strictSR` (126) | `Sr l = strictSR l/10^10`, StrictTariff:38; unscreened `Sr`, NewTariff:38 | MATCH |
| `z = e·2^b/10^12` over the `ws` rows (127) | `z i = e/10^12·2^b`, NewTariff:37 | MATCH (`scriptZ_eq`) |
| `f_i = w_i·z[8+i]·rate[i]`, with `w = z[12], z[13], z[14], 1` (131) | `f l = sib l·zC l·rate l`, NewTariff:43; `sib`, :39 (`sib 3 = 1`); `zC l = z(8+l)`, :42 | MATCH (`scriptStep_eq`) |
| `avg = Σ wt[i]·z[i+1]` (132) | `avg`, NewTariff:46 | MATCH |
| `mid = s2·z5·(s3·z6·z7 + f3·y) + f2·y` (133) | the shared inner term of `fresh` and `reused`, NewTariff:48-49 (`zT l = z(4+l)`, :40) | MATCH: the script names a subterm that Lean writes twice |
| `fresh = s0·(s1·z4·mid + f1·y) + f0·y` (134) | `fresh`, NewTariff:48 | MATCH |
| `reused = z8·(z9·(mid + z13·y) + z12·y)` (135) | `reused`, NewTariff:49 (`zC 0 = z 8`, `zC 1 = z 9`, `sib 1 = z 13`, `sib 0 = z 12`) | MATCH |
| `zr·((1-acc)·v + acc·(6j/2160·v + avg·fresh + 36j/(2160·4992·512)·z15·reused))` (136-137) | `step`, NewTariff:50-52: `j·(6/Z3)` and `j·(6/Z3)·(6/Z1)/512` | MATCH, regrouped (`scriptStep_eq`) |
| `step(j, u[j]/10^6, u[j+1]/10^6) ≤ u[j]/10^6` for `j < 26` (154; unscreened: 220) | `exact_level`, NewTariff:53; `Uq`, :44 | MATCH |
| `u[26] = 10^6`, so the last level is 1 (`levels = [1]`, 141) | `signs`: `∀ j ≤ 26, 1 ≤ Uq j`, NewTariff:55; `run_le` base case, NewRerun:72 | MATCH: Lean needs only `Uq 26 ≥ 1` |
| `z[0]·zr·u[0]/10^6 < 65536` (155; unscreened: 221) | `moment_lt`, NewTariff:57 | MATCH |
| `ws` rows: `d > 0`, `16·a·d ≤ (d·b+c)·3744996`, `(10^12)^d << c ≤ e^d` (119-120; unscreened: 217-218) | `ws_ok`, NewTariff:32-35 (`2^c·(10^12)^d ≤ e^d`) | MATCH |
| `rows == ws[·][0]`, with `fs(w) = Σ_{j=2}^{45} min(w·2^(j+1), 2049)·(cap_j + 1) + 96` (109-118) | `ws_n` and `rows`, NewTariff:36, :25-30; `FS = build + reserve`, :22, :17; `build`, `caps44`, `letters`, Signing:11-14 | MATCH: the cap list `7×4, 6×4, 8×24, 7×12, 11, 35` is `caps44 ++ [11,35]` |
| Unscreened check: `s0..s3` and `rate` from `audit` at limit 22, not parsed (206-207) | `newSR`, `newQ`, Bridge:12, :11 | MATCH in value, not in source. Rerunning `Uniform2753R1Guard.audit` on the unscreened census gives `newQ = 236, 259, 243, 253` and `newSR` exactly. At limit 2 the script asserts the same against the strict values (198). |
| `replay` (140-151): solves each level for the least `v`, backwards from 1 | none | MISSING, and not needed: Lean checks the declared `U`. `replay` gives the decision table's interval and is no part of the certificate. |
| What `step` bounds: skip mass, fresh bill, reused bill | `Law`, `combine`, `Law.bound`, NewRerun:17-70 (`ZR·combined = step`, by `ring`) | Lean only: the script checks the inequality and does not model the frames |

## What is missing in Lean

1. **The strict sheet is not on `main`.** `Uniform2754ChainServiceNewStrictTariff` and
   `Uniform2753StrictBridge` are only in the private tree. They pass the lead's build
   (lead-build/priv-src, identical to the w2-reduction copies).
2. **The strict sheet has no retry induction.** Nothing imports `StrictTariff`, and no strict
   `Rerun` exists anywhere. A copy of
   [Uniform2754ChainServiceNewRerun.lean](../../src/Uniform2754ChainServiceNewRerun.lean) opened on
   `StrictTariff` would supply it: `combine` is `ring` on the same text, and `Law.bound` uses only
   `exact_level`, `signs` and `moment_lt`.

## Lean lemmas

[Uniform2753StepRecurrenceMatch.lean](../../src/Uniform2753StepRecurrenceMatch.lean), namespace
`Uniform2753.Service.Tariff.ScriptMatch`:

* `scriptStep z s q j v y` transcribes the script's `step`, lines 130-138, with its literals.
* `stepForm z Sr rate j v u` is `Tariff.step` with its data abstracted; `step_eq_stepForm` proves
  that by `rfl`.
* `literals`: `zr = ZR`, `acc = acceptance`, `wtS i = wt i` for `i < 3`, `Z1 = 4992`, `Z3 = 2160`,
  and the script's bit list equals `B i` for `i < 4`.
* `scriptStep_eq`: `scriptStep z s q j v y = stepForm z s (rateS q) j v y` for all data. It covers
  every sheet, the strict one included.
* `scriptStep_tariff`: at the NewTariff data, `scriptStep z (newSR/10^10) newQ j v y = step j v y`.
* `scriptZ_eq`: the script's `z` is `Tariff.z` at every index.

All of them are at the 2,753 parameters. At 2,752 the sheet has to be regenerated. Its recurrence
has the same shape, so `scriptStep_eq` carries over unchanged.
