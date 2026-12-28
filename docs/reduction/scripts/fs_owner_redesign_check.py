"""Independent clean-room exact-rational verification of `docs/reduction/FSOwnerRedesign2752.md`.

Built directly from the note's mathematical specification and the Lean sources on `main`,
without reading, importing, or running `docs/reduction/scripts/fs_owner_redesign.py`:
  - `src/Uniform2752StrictSheet.lean`   (`strict2752.ws`, `acc2752`)
  - `src/Uniform2752BridgeStrict.lean`  (`strict.NX`, `strict.NS`, `strict.Q`, `strict.SR`, `strict.O`)
  - `src/Uniform2752Bridge.lean`        (`chance`, `skip`, `tape`, `loss`, `rate`)
  - `src/Uniform2753ScreenRates.lean`   (`roundUp`, `powUpper`)
  - `src/Uniform2752CapCheck.lean` & `src/Alias29PortNumbers.lean` (`S`, `D`, `expU`, `phiU`, `exL`, `upper`, `byModulus`)
  - `src/Uniform2752TariffRerun.lean`   (`Sheet.rowOK`)
  - `src/Alt131.lean` & `src/Uniform2754Signing.lean` (`BUDGET_SIGN`, `KH`, `ZR`, `Z1`, `Z3`, `B`, `wt`)
"""

from decimal import Decimal, getcontext
from fractions import Fraction
from math import ceil
from pathlib import Path
import re

getcontext().prec = 80

ROOT = Path(__file__).resolve().parents[3]

# ============================================================================
# 1. Constants from Lean sources (`Alt131.lean`, `Uniform2754Signing.lean`, `Uniform2752BridgeStrict.lean`)
# ============================================================================
BUDGET_SIGN = 3744996
KH = (1 << 24) // 131  # 128070
ZR = Fraction(1) + Fraction(29613885, 10**13)
B_BITS = [19, 23, 28, 34]
Z1, Z3 = 4992, 2160

WT = [Fraction(745, 1044), Fraction(943, 3393), Fraction(115, 13572)]
assert sum(WT) == 1

RAW = 81
BASE_ACC = 39 * 135 * (255**3)
Q2_ACC = (1 << 62) // (255**6)
ACC_2752 = Fraction((1 << RAW) * BASE_ACC * (255**12) * (Q2_ACC * 5713), 1 << 256)

NX = [
    3200990800998976256042389329134010,
    3133848225165727269093951078903182,
    3125430406857011707020086152918290,
    3148529139868753445447607718517575,
]
NS = [
    3199870010607987969621066592200204,
    3127270784207558939199338161207618,
    3124360516055023266339040816760370,
    3141662660077027915844630148661146,
]
Q_INT = [3502, 20989, 3424, 21809]
SR_INT = [11921100467, 11974504509, 11976707271, 11963683173]
O_OLD = [722181, 898520, 1090041, 1328199]
N_NEW = [1150000, 1100000]


# ============================================================================
# 2. Helpers: `fs_build`, `Cap2752.byModulus`, `powUpper`, and `Sheet.rowOK`
# ============================================================================
LETTERS = [8, 8, 8, 8, 8, 8, 7, 7, 7]
CAPS44 = [7, 7, 7, 7, 6, 6, 6, 6] + [x for x in LETTERS for _ in range(4)]


def fs_build(u: int) -> int:
    ext = CAPS44 + [11, 35]
    return sum(min(u * (1 << (j + 1)), 2049) * (ext[j] + 1) for j in range(2, 46))


S_SCALE = 1 << 160
D_SCALE = 4096


def expU_exact(x: int, f: int, j: int = 0, t: int = S_SCALE) -> int:
    acc = 0
    while f > 0:
        acc += t
        t = (t * x) // (S_SCALE * (j + 1)) + 1
        j += 1
        f -= 1
    return acc + 2 * t


def phiU_exact(mn: int, zn: int, g: int, f: int, k: int = 0, a: int = S_SCALE, y: int = 0) -> int:
    acc = 0
    while f > 0:
        acc += (a * expU_exact(y, g, 0, S_SCALE)) // S_SCALE + 1
        a = (a * mn) // (D_SCALE * (k + 1)) + 1
        y = (y * zn) // D_SCALE + 1
        k += 1
        f -= 1
    return acc + 2 * ((a * expU_exact(y, g, 0, S_SCALE)) // S_SCALE + 1)


def exL_exact(ln: int, f: int, j: int = 0, t: int = S_SCALE) -> int:
    acc = 0
    while f > 0:
        acc += t
        t = (t * ln) // (D_SCALE * (j + 1))
        j += 1
        f -= 1
    return acc + t


def upper_exact(m: int, x: int) -> int:
    r = S_SCALE
    for _ in range(m):
        r = (r * x) // S_SCALE + 1
    return r


def by_modulus(b: int, n: int, T: int, mn: int, zn: int, f: int, e: int) -> bool:
    L = exL_exact(b * mn, n, 0, S_SCALE)
    P = upper_exact(b, phiU_exact(mn, zn, f, f, 0, S_SCALE, (S_SCALE * mn) // D_SCALE + 1))
    lhs = P * S_SCALE * (D_SCALE**T) * (1 << (e + 10))
    rhs = 1023 * (zn**T) * (L * L)
    return lhs <= rhs and 1 <= L and 1 <= zn <= D_SCALE and 2 * mn <= (f + 1) * D_SCALE


def round_up_pow(x: Fraction, bits: int = 80) -> Fraction:
    scale = 1 << bits
    num = (x.numerator * scale + x.denominator - 1) // x.denominator
    return Fraction(num, scale)


def round_down_pow(x: Fraction, bits: int = 160) -> Fraction:
    scale = 1 << bits
    num = (x.numerator * scale) // x.denominator
    return Fraction(num, scale)


def pow_upper(x: Fraction, k: int, n: int, bits: int = 80) -> Fraction:
    assert 0 <= n < (1 << k)
    if k == 0:
        return Fraction(1)
    sub = pow_upper(x, k - 1, n // 2, bits)
    val = (x if (n % 2 == 1) else Fraction(1)) * (sub * sub)
    return round_up_pow(val, bits)


def pow_lower(x: Fraction, k: int, n: int, bits: int = 160) -> Fraction:
    assert 0 <= n < (1 << k)
    if k == 0:
        return Fraction(1)
    sub = pow_lower(x, k - 1, n // 2, bits)
    val = (x if (n % 2 == 1) else Fraction(1)) * (sub * sub)
    return round_down_pow(val, bits)


def row_ok(w_tuple: tuple[int, int, int, int, int]) -> bool:
    a, b, c, d, e = w_tuple
    return (
        d > 0
        and 16 * a * d <= (d * b + c) * BUDGET_SIGN
        and (1 << c) * (10**12) ** d <= e**d
    )


def build_least_witness(a: int, max_den: int = 16384) -> tuple[int, int, int, int, int]:
    b, rem = divmod(16 * a, BUDGET_SIGN)
    if rem == 0:
        best_c, best_d = 0, 1
    else:
        lo_n, lo_d = 0, 1
        hi_n, hi_d = 1, 1
        best_c, best_d = 1, 1
        while True:
            mn, md = lo_n + hi_n, lo_d + hi_d
            if md > max_den:
                break
            if mn * BUDGET_SIGN >= rem * md:
                best_c, best_d = mn, md
                hi_n, hi_d = mn, md
                if mn * BUDGET_SIGN == rem * md:
                    break
            else:
                lo_n, lo_d = mn, md
    c, d = best_c, best_d
    rhs = (1 << c) * (10**12) ** d
    est = int((Decimal(2) ** (Decimal(c) / Decimal(d))) * Decimal(10**12))
    lo, hi = max(1, est - 5), est + 5
    while lo**d > rhs:
        lo -= 5
    while hi**d < rhs:
        hi += 5
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**d >= rhs:
            hi = mid
        else:
            lo = mid + 1
    wtup = (a, b, c, d, lo)
    assert row_ok(wtup)
    return wtup


def dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def main() -> None:
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")

    for i in range(4):
        assert Q_INT[i] == ceil(Fraction((NX[i] - NS[i]) * 10**7, NX[i]))
        h_i = Fraction(KH * NS[i], 1 << 144)
        assert SR_INT[i] == ceil(Fraction(10**10) * ZR * h_i / (1 - ZR * (1 - h_i)))

    p2752 = (ROOT / "src/Uniform2752StrictSheet.lean").read_text(encoding="utf-8")
    ws_main_blk = re.search(r"ws := \[([^\]]+)\]", p2752)[1]
    ws_main = [tuple(map(int, m)) for m in re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", ws_main_blk)]
    assert len(ws_main) == 16 and all(row_ok(w) for w in ws_main)

    # 1. Calling limits & pair caps
    owner_profiles_new = {
        16: ([12250, 2640, 1250, 616], 25),
        32: ([12250, 2640, 1250, 162, 274], 17),
        64: ([12250, 2640, 1250, 162, 77, 211], 15),
    }
    print("=== [1] Calling Limits & Enlarged Pair Counts ===")
    for idx, w in enumerate((16, 32, 64), start=1):
        caps, k_half = owner_profiles_new[w]
        d = len(caps)
        assert (1 << d) == w
        J = sum((1 << i) * caps[i - 1] for i in range(1, d))
        C = J + w * (caps[-1] + 8 * (2 * k_half + 20))
        work = C + J + N_NEW[0]
        total_inc = fs_build(w) + 96 + 1 + work
        sheet_row_plus = ws_main[idx][0] + 1250000
        prof_pairs = [(1, c) for c in caps] + [(0, k_half), (0, 5)]
        p_cnt = 0
        for b_flag, m in reversed(prof_pairs):
            p_cnt = 2 * ((8 if b_flag == 0 else 1) * (m * (m - 1) // 2) + p_cnt)
        print(
            f"  w={w:2d}: C={C:6d}, J={J:5d}, work={work:7d}, total={total_inc:7d} <= row[{idx}]+1250000={sheet_row_plus:7d} "
            f"(slack {sheet_row_plus - total_inc:5d}), pairs={p_cnt} < 2^30 ({p_cnt < (1 << 30)})"
        )
        assert (C, J, work, total_inc) in {
            (63876, 45060, 1258936, 2039176),
            (70244, 47652, 1267896, 2061967),
            (89220, 50116, 1289336, 2096726),
        }
        assert total_inc <= sheet_row_plus and p_cnt < (1 << 30)

    ht0_nonroot = [11800, 2540, 1214, 448, 293, 129, 74, 64]
    sum_1_to_8 = sum((1 << i) * ht0_nonroot[i - 1] for i in range(1, 9))
    ht0_double_internal_plus_tips = 2 * sum_1_to_8 + 512 * 8
    assert ht0_double_internal_plus_tips == 192352
    assert 192352 + 570411 + 1100000 == 1862763 <= 1870411
    ht0_pairs = sum((1 << (i - 1)) * 2 * (c * (c - 1) // 2) for i, c in enumerate(ht0_nonroot + [8], start=1))
    assert ht0_pairs < (1 << 29)
    print(f"  HT0: 2*internal + tips = {ht0_double_internal_plus_tips}, total = 1862763 <= 1870411 (slack 7648), pairs = {ht0_pairs} < 2^29")

    # 2. Cap2752.byModulus join certificates
    join_certs = [
        (128, 12250, 1150000, 754068, 4068, 373, 40),
        (512, 2640, 12250, 29669, 3826, 95, 40),
        (512, 1250, 2640, 12814, 3680, 95, 29),
        (256, 616, 1250, 12960, 3630, 95, 17),
        (16, 162, 1250, 84098, 3810, 95, 24),
        (124, 11800, 1100000, 747027, 4068, 369, 40),
        (512, 2540, 11800, 25827, 3898, 95, 25),
        (512, 1214, 2540, 12081, 3719, 95, 19),
    ]
    print("\n=== [2] Exact `Cap2752.byModulus` Verification (8 Join Certificates) ===")
    for mod_b, child_n, target, mn, zn, f_deg, e_bits in join_certs:
        ok = by_modulus(mod_b, child_n, target - 1, mn, zn, f_deg, e_bits)
        print(f"  byModulus(b={mod_b:3d}, n={child_n:5d}, T={target-1:7d}, mn={mn:6d}, zn={zn:4d}, f={f_deg:3d}, e={e_bits:2d}) = {ok}")
        assert ok

    short_owner_w16 = (1 + 2) * Fraction(1023, 1 << 50) + 4 * Fraction(1023, 1 << 39) + 8 * Fraction(1023, 1 << 27)
    short_owner_w32_64 = (1 + 2) * Fraction(1023, 1 << 50) + 4 * Fraction(1023, 1 << 39) + 8 * Fraction(1023, 1 << 34)
    short_ht0 = Fraction(1023, 1 << 50) + 2 * Fraction(1023, 1 << 35) + 4 * Fraction(1023, 1 << 29) + Fraction(23600 * 124, 1 << 120)
    assert short_owner_w16 < Fraction(1, 8192)
    assert short_owner_w32_64 < Fraction(1, 8192)
    assert short_ht0 < Fraction(1, 8192)

    # 3. Power witnesses & failure rates
    print("\n=== [3] Power Witnesses & Failure Rates F_0, F_1 ===")
    w_1250000 = build_least_witness(1250000, 16384)
    w_1870411 = build_least_witness(1870411, 16384)
    r_1250000 = Fraction(w_1250000[4] * (1 << w_1250000[1]), 10**12)
    r_1870411 = Fraction(w_1870411[4] * (1 << w_1870411[1]), 10**12)
    print(f"  r^1250000: {w_1250000} -> {dec(r_1250000):.12f}")
    print(f"  r^1870411: {w_1870411} -> {dec(r_1870411):.12f}")

    l_rates = [Fraction(39, 1 << 36) + Fraction(1, 1 << 79), Fraction(1, 1 << 33) + Fraction(1, 1 << 85)]
    b_rates = [Fraction(1, 1 << 19), Fraction(1, 1 << 23)]
    q_rates = [Fraction(q, 10**7) for q in Q_INT]
    h_rates = [Fraction(KH * ns, 1 << 144) for ns in NS]

    f_modes: dict[str, list[Fraction]] = {
        "bridge_skip64_pow80": [],
        "screen_exact_pow80": [],
        "tight_pow160_up": [],
        "tight_pow160_lo": [],
    }
    for i in range(2):
        skip_64 = Fraction((1 << 64) - ((KH * NS[i] * (1 << 64)) >> 144), 1 << 64)
        assert 1 - h_rates[i] <= skip_64
        old_bridge = l_rates[i] + pow_upper(skip_64, 22, O_OLD[i], 80) + q_rates[i] ** 14
        assert old_bridge < b_rates[i]
        f_modes["bridge_skip64_pow80"].append(l_rates[i] + pow_upper(skip_64, 22, N_NEW[i], 80) + q_rates[i] ** 14 + b_rates[i] / 8192)
        f_modes["screen_exact_pow80"].append(l_rates[i] + pow_upper(1 - h_rates[i], 22, N_NEW[i], 80) + q_rates[i] ** 14 + b_rates[i] / 8192)
        f_modes["tight_pow160_up"].append(l_rates[i] + pow_upper(1 - h_rates[i], 22, N_NEW[i], 160) + q_rates[i] ** 14 + b_rates[i] / 8192)
        f_modes["tight_pow160_lo"].append(l_rates[i] + pow_lower(1 - h_rates[i], 22, N_NEW[i], 160) + q_rates[i] ** 14 + b_rates[i] / 8192)
        print(f"  Layer i={i}: old={dec(old_bridge):.12e} < B_{i}={dec(b_rates[i]):.12e}; F_{i}={dec(f_modes['bridge_skip64_pow80'][i]):.12e}")

    assert f_modes["bridge_skip64_pow80"][0] < Fraction(1465, 10**12)
    assert f_modes["bridge_skip64_pow80"][1] < Fraction(2763, 10**12)

    # 4. Physical recurrence & tolerance on F_0
    z_sheet = [Fraction(e * (1 << b), 10**12) for (_a, b, _c, _d, e) in ws_main]
    sr_rat = [Fraction(s, 10**10) for s in SR_INT]
    z_owner = WT[0] * z_sheet[1] + WT[1] * z_sheet[2] + WT[2] * z_sheet[3]
    m2 = Fraction(6, 2160)
    m_strata = [m2 * Fraction(6, 4992 * 512), m2 / 512, m2]
    h_prods = [r_1870411 * z_sheet[10] * z_sheet[11], z_sheet[10] * z_sheet[11], z_sheet[11]]

    def run_physical(F0: Fraction, F1: Fraction, round_u: bool = True) -> tuple[Fraction, list[Fraction]]:
        d0 = z_owner * r_1250000
        d1 = r_1870411
        a_c = [
            z_owner * sr_rat[0] + d0 * b_rates[0],
            z_sheet[4] * sr_rat[1] + d1 * b_rates[1],
            z_sheet[5] * sr_rat[2],
            z_sheet[6] * sr_rat[3],
        ]
        f_c = [
            d0 * F0,
            d1 * F1,
            z_sheet[10] * (Fraction(1, 1 << B_BITS[2]) + q_rates[2] ** 14),
            z_sheet[11] * (Fraction(1, 1 << B_BITS[3]) + q_rates[3] ** 14),
        ]
        u_lv = [Fraction(0)] * 27
        u_lv[26] = Fraction(1)
        for j in range(25, -1, -1):
            Y = [Fraction(0)] * 4
            cur = z_sheet[7]
            for i in range(4):
                cur = a_c[i] * cur + f_c[i] * u_lv[j + 1]
                Y[i] = cur
            yj = Y[3] + Fraction(6 * j, 5) * sum(m_strata[i] * Y[i] * h_prods[i] for i in range(3))
            denom = 1 - ZR * (1 - ACC_2752 + ACC_2752 * Fraction(j, 360))
            assert denom > 0
            raw_u = ZR * ACC_2752 * yj / denom
            u_lv[j] = Fraction(ceil(raw_u * 10**6), 10**6) if round_u else raw_u
            assert u_lv[j] > 1
        return z_sheet[0] * ZR * u_lv[0], u_lv

    print("\n=== [4] Physical Recurrence Moment & Tolerance on F_0 ===")
    u0_set = set()
    for name, (f0_m, f1_m) in f_modes.items():
        mom_m, u_m = run_physical(f0_m, f1_m, round_u=True)
        u0_int = int(u_m[0] * 10**6)
        u0_set.add(u0_int)
        assert ceil(mom_m * 10**6) == 65505498629
        print(f"  {name:22s}: U_0={u0_int}, moment={dec(mom_m):.9f} (spare {Decimal(65536) - dec(mom_m):.9f})")
    assert u0_set == {20323946064}

    f0_base, f1_base = f_modes["bridge_skip64_pow80"]
    lo_r, hi_r = f0_base, Fraction(1, 100)
    assert run_physical(hi_r, f1_base, round_u=True)[0] > 65536
    for _ in range(220):
        mid = (lo_r + hi_r) / 2
        if run_physical(mid, f1_base, round_u=True)[0] <= 65536:
            lo_r = mid
        else:
            hi_r = mid

    print(
        f"  F_0 tolerance: F_0={dec(f0_base):.12e}, F_0_max={dec(lo_r):.12e}, "
        f"slack={dec(lo_r - f0_base):.12e}, ratio={dec(lo_r / f0_base):.4f}x"
    )


if __name__ == "__main__":
    main()
