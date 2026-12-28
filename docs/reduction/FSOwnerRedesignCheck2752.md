# Independent exact-rational check of the 2,752 physical-order redesign

**Independent clean-room arithmetic check, unrefereed.**
This note records an independent exact-rational cross-check of the
candidate physical-order signing moment, calling limits, join
shortage certificates, and owner failure-rate tolerance in
[Longer searches at 2,752 bytes](FSOwnerRedesign2752.md), built
directly from the recurrence in that note and the Lean sources on
`main` without reading, importing, or running
[fs_owner_redesign.py](scripts/fs_owner_redesign.py).

Reproduce from the repository root with assertions enabled:

```sh
python3 -I -B docs/reduction/scripts/fs_owner_redesign_check.py
```

---

## 1. Sources and independent witness construction

All inputs are taken directly from the Lean definitions on `main`:

* `BUDGET_SIGN = 3744996`, `KH = 2^24 / 131 = 128070`,
  `ZR = 1 + 29613885 / 10^13`, `B = [19, 23, 28, 34]`,
  `Z1 = 4992`, `Z3 = 2160` ([Alt131.lean](../../src/Alt131.lean)).
* `wt = [745/1044, 943/3393, 115/13572]` and `fs_build(16/32/64) = 780143 / 793974 / 807293`
  ([Uniform2754Signing.lean](../../src/Uniform2754Signing.lean)).
* `acc2752` (`K = 5713`) and the 16 row witnesses `strict2752.ws`
  (`z[0..15]`) ([Uniform2752StrictSheet.lean](../../src/Uniform2752StrictSheet.lean) 39–43).
* `strict.NX`, `strict.NS`, `strict.Q = [3502, 20989, 3424, 21809]`,
  `strict.SR = [11921100467, 11974504509, 11976707271, 11963683173]`,
  and `strict.O = [722181, 898520, 1090041, 1328199]`
  ([Uniform2752BridgeStrict.lean](../../src/Uniform2752BridgeStrict.lean) 24–38),
  each verified from `NX` and `NS`.
* `Cap2752.byModulus` with `S = 2^160`, `D = 4096`, `expU`, `phiU`,
  `exL`, and `upper`
  ([Uniform2752CapCheck.lean](../../src/Uniform2752CapCheck.lean) 11–22,
  [Alias29PortNumbers.lean](../../src/Alias29PortNumbers.lean) 4–28).

For the two enlarged block factors `r^1250000` and `r^1870411`, the
checker independently constructs rational upper convergents `(b, c, d, e)`
with `d ≤ 16384` satisfying `Sheet.rowOK`
([Uniform2752TariffRerun.lean](../../src/Uniform2752TariffRerun.lean)):

| Exponent `a` | Witness `(a, b, c, d, e)` | Rational value `e · 2^b / 10^12` |
|---:|---|---:|
| `1,250,000` | `(1250000, 5, 637, 1871, 1266159932313)` | `40.517117834016` |
| `1,870,411` | `(1870411, 7, 6558, 6617, 1987677325728)` | `254.422697693184` |

---

## 2. Calling limits, pair caps, and `byModulus` join certificates

1. **Enlarged deterministic calling limits (`OFFERS = 1150000` owner, `1100000` HT0):**

   | Phase | `C` | `J` | Search work | With setup & `96 + 1` | Covering budget | Slack | Pair count |
   |---|---:|---:|---:|---:|---:|---:|---:|
   | Owner `w = 16` | `63,876` | `45,060` | `1,258,936` | `2,039,176` | `row[1] + 1250000 = 2,061,372` | `22,196` | `173,341,810 < 2^30` |
   | Owner `w = 32` | `70,244` | `47,652` | `1,267,896` | `2,061,967` | `row[2] + 1250000 = 2,078,683` | `16,716` | `171,714,530 < 2^30` |
   | Owner `w = 64` | `89,220` | `50,116` | `1,289,336` | `2,096,726` | `row[3] + 1250000 = 2,102,862` | `6,136` | `172,077,378 < 2^30` |
   | HT0 (`1100000`) | — | — | `192,352 + 1,100,000` | `1,862,763` | `1,870,411` | `7,648` | `162,392,136 < 2^29` |

2. **Join certificates (`Cap2752.byModulus` at `T = target - 1`):**
   All eight integer certificates `(b, n, target - 1, mn, zn, f, e)`
   evaluate to `true`. Summing `1023 / 2^(e + 10)` with tree
   multiplicities `(1, 2, 4, 8)` for owner and `(1, 2, 4)` plus the
   incomplete residue term `23600 · 124 / 2^120` for HT0 gives:
   * Owner `w = 16`: `6.098300 × 10^-5 < 1 / 8192 = 1.220703 × 10^-4`
   * Owner `w = 32, 64`: `4.838175 × 10^-7 < 1 / 8192`
   * HT0: `7.681491 × 10^-6 < 1 / 8192`.

3. **Old-prefix and enlarged failure rates (`i = 0` owner, `i = 1` HT0):**
   With `L_0 = 39/2^36 + 2^-79`, `L_1 = 2^-33 + 2^-85`, `B_0 = 2^-19`,
   `B_1 = 2^-23`, `h_i = KH · NS_i / 2^144`, and `q_i = Q_i / 10^7`:
   * Old prefix `L_0 + (1 - h_0)^722181 + q_0^14 ≤ 1.723975466908 × 10^-6 < B_0 = 1.907348632812 × 10^-6`.
   * Old prefix `L_1 + (1 - h_1)^898520 + q_1^14 ≤ 9.823509326080 × 10^-8 < B_1 = 1.192092895508 × 10^-7`.
   * New failure rate `F_0 = L_0 + (1 - h_0)^1150000 + q_0^14 + B_0 / 8192 = 1.464148187586 × 10^-9 < 1.465 × 10^-9`.
   * New failure rate `F_1 = L_1 + (1 - h_1)^1100000 + q_1^14 + B_1 / 8192 = 2.762775576929 × 10^-9 < 2.763 × 10^-9`.

---

## 3. Physical-order moment, spare, and `F_0` tolerance

Evaluating the physical-order recurrence (`Y_-1 = z_7`,
`Y_i = a_i Y_(i-1) + f_i u` for `i = 0..3`, shared-prefix sum
`y_j(u)` with `m_2 = 6/2160`, `m_1 = m_2 / 512`,
`m_0 = m_2 · 6 / (4992 · 512)`, and upward millionth rounding on
`u_25 .. u_0` from `u_26 = 1`) yields the same integer
`U_0 = 20,323,946,064` (in `10^-6` units) whether `(1 - h_i)^N_i` is
bounded via `Bridge` (`skip / 2^64` with `powUpper` at `2^-80`),
`ScreenRates` (`exact 1 - h` with `powUpper` at `2^-80`), or tight
`2^-160` lower and upper rational brackets:

| Evaluation mode | `U_0` (`10^-6`) | Moment `z_0 · zr · u_0` | Spare vs `65,536` |
|---|---:|---:|---:|
| Exact rational (`u_j` ceiled at `10^-6`) | `20,323,946,064` | **`65,505.498628232`** (`65,505.498629` ceiled) | **`30.501371768`** (`30.501371`) |
| Exact rational (unrounded `u_j`) | — | `65,505.498626397` | `30.501373603` |
| 80-digit real `R^a = 2^(16a / 3744996)` (`u_j` ceiled at `10^-6`) | — | `65,505.475330313` | `30.524669687` |

### Tolerance on the owner failure rate `F_0`

Holding `F_1 = 2.762775576929 × 10^-9` and `D_0 = Z · r^1250000`
fixed, the largest integer `U_0` satisfying `z_0 · zr · (U_0 / 10^6) ≤ 65536`
is `U_0 = 20,333,409,517` (`65,535.999998662`, vs
`20,333,409,518 → 65,536.000001885`). High-precision exact-rational
bisection (220 bits) gives:

* **Baseline `F_0`:** `1.464148187586 × 10^-9`
* **Maximum `F_0` (`u_j` ceiled at `10^-6`):** `F_0,max = 2.005428979693 × 10^-9`
  (unrounded exact-`u_j` threshold: `2.005429003429 × 10^-9`)
* **Additive headroom (`F_0,max - F_0`):** `+5.412807921069 × 10^-10` (`+0.5413 × 10^-9`)
* **Multiplicative tolerance (`F_0,max / F_0`):** **`1.3697x`** (`+36.97%`)
* **Local sensitivity `∂(moment)/∂F_0`:** `5.631893 × 10^10` moment units per unit `F_0`
* **Minimum owner offer count closing `< 65,536`** (at fixed `D_0 = Z · r^1250000`, `L_0`, `q_0^14`, `B_0 / 8192`): `N_0 ≥ 1,117,550` (versus `1,150,000` in the redesign).
