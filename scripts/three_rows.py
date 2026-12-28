#!/usr/bin/env python3
"""Emit Lean modules that check one row of the three-grid `bound` by kernel evaluation.

Usage (from the repository root):
    python3 -I -B scripts/three_rows.py CAPS.json OUTDIR [--cells-per-file N] [--tables]
                                        [--name PREFIX] [--no-bound]

CAPS.json gives the caps W i j k s q on the 510 label-free shapes of one row:
    {"row": 0,                       # i, 0..24 (census n = i + 4)
     "default": "1",                 # rational used where no table is given
     "cells": {"4,1,0": ["1", "3/2", ...]}}   # optional "j,k,s": 510 rationals
Each list is indexed by `shapeIdx` (see the emitted Caps module): for e = 0..3,
first the empty shape, then marker (i, x) for i = 0..8-e, x = 0..2^i/2.

The emitted modules, with P = PREFIX (default Uniform2754ChainThreeRowR<i>):
    P + "Tab<c>"  table chunks (only with tables)
    P + "Caps"    the caps `capsW : ShapeCaps`, `inner`, and the cell literals `lit j k`
    P + "Cell<c>" one theorem per active cell: inner capsW i j k _ = lit j k, by decide +kernel
    P             the row: shapeOverrun capsW i j k = closed form in lit (all cells),
                  the literal row check by decide +kernel, and `row`, which applies
                  `shapeRow` to give the `byGrid` bound row at U := lift (liftShape capsW).

Python computes only the inner shape sums (cost, eligibility and cap on shapes);
the kernel re-evaluates every one of them, so a wrong Python value fails the build.
`weight`, `tripleCell`, `reserveTicks` and `debit` are evaluated by the kernel only,
in the row module; with --no-bound the row check and `row` are left out (for timing
caps that do not satisfy the bound).
"""
import json, os, re, sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NS = "Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three"
CUBIC = {19, 23, 25, 26, 27}


def monus(a, b):
    return a - b if a > b else 0


def load_caps():
    """Ordinary2754.cap n for n = 3..28, read from the Lean sources."""
    caps = {}
    for f in ("Uniform2754OrdinaryGapLimits.lean", "Alias29WaveNumbers.lean"):
        for m in re.finditer(r"^def cap(\d+) : ℕ := (\d+)\s*$",
                             open(os.path.join(ROOT, "src", f)).read(), re.M):
            n = int(m.group(1))
            if 3 <= n <= 28 and n not in caps:
                caps[n] = int(m.group(2))
    assert sorted(caps) == list(range(3, 29)), sorted(caps)
    return caps


CAP = None


def bound(z, n):
    return (z // 65536 ** n) % 4096


def window(q, z, n, w):
    if n == 0:
        return min(w, bound(z, 0))
    inner = (q + window(q, z, n - 1, 2 * w)) // 2 if w <= 1024 else w
    return min(w, min(bound(z, n), inner))


def residual(q, z, t, h, w):
    return 0 if t + h == 46 else window(q, z, monus(46, t + h), w)


def long_goal(q, z, t, J):
    return monus(monus(512, (residual(q, z, t, 11, 1024) + 1) // 2), q * 2 ** monus(9, J))


def demand(q, z, j, e):
    return 0 if e == 0 else long_goal(q, z, j + e + 1, monus(8, e))


def needed(n, j, e):
    return 0 if j in CUBIC else demand(n, CAP[n], j, e)


def amount(w, h, i, x):
    d = 2 ** monus(monus(h, i), 1)
    v = min(w, (2 * x + 1) * d) - max(0, (2 * x - 1) * d)
    return v if v > 0 else 0


def share(d, m):
    return Fraction(min(d, m), d) if d else Fraction(0)


def point(d, e, i, x):
    return share(d, monus(amount(512, 10, i, x), 2 ** monus(9, monus(8, e))))


SHAPES = []          # (e, None) or (e, (i, x)), in shapeIdx order
for _e in range(4):
    SHAPES.append((_e, None))
    for _i in range(8 - _e + 1):
        for _x in range(2 ** _i // 2 + 1):
            SHAPES.append((_e, (_i, _x)))
assert len(SHAPES) == 510


def fraction_s(n, j, q):
    e, m = q
    d = needed(n, j, e)
    if m is None:
        return Fraction(1 if d == 0 else 0)
    return Fraction(0) if d == 0 else point(d, e, m[0], m[1])


def near(s):
    return 0 if s == 1 else 1


def cost_s(n, j, s, k, q):
    return Fraction(16 * 2 ** k * 2 ** (j + 1 + near(s)) * 2) * fraction_s(n, j, q)


def feasible_s(j, s, k, q):
    e, m = q
    base = 6 <= k + j or s == 2
    return base if m is None else base and 6 <= k + j + e + m[0]


def eligible_s(n, j, s, k, q):
    return feasible_s(j, s, k, q) and fraction_s(n, j, q) > 0 and q[0] <= monus(3, j % 4)


def mult(n, q):
    return Fraction(1) if q[1] is None else Fraction(monus(n, 3))


def active(j, k):
    return 1 <= j <= 27 and 5 <= k + j


def lean_q(x):
    x = Fraction(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)" if x >= 0 else f"(({x.numerator}) : ℚ)"
    return f"(({x.numerator}) / {x.denominator} : ℚ)"


HEADER_T = """namespace {NS}
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Grant
namespace Project
namespace Opening
namespace {P}
"""
FOOTER_T = """end {P}
end Opening
end Project
end Grant
end
end {NS}
"""


def main(argv):
    global CAP
    args = [a for a in argv if not a.startswith("--")]
    opts = {}
    it = iter(argv)
    for a in it:
        if a in ("--cells-per-file", "--name"):
            opts[a] = next(it)
        elif a.startswith("--"):
            opts[a] = True
    caps_file, out = args[0], args[1]
    per = int(opts.get("--cells-per-file", 8))
    spec = json.load(open(caps_file))
    I = int(spec["row"])
    assert 0 <= I < 25
    n = I + 4
    P = opts.get("--name", f"Uniform2754ChainThreeRowR{I}")
    default = Fraction(spec.get("default", "0"))
    given = {tuple(map(int, key.split(","))): [Fraction(v) for v in vals]
             for key, vals in spec.get("cells", {}).items()}
    for key, vals in given.items():
        assert len(vals) == 510, (key, len(vals))
    tables = bool(given) or bool(opts.get("--tables"))
    CAP = load_caps()
    os.makedirs(out, exist_ok=True)

    def W(j, k, s, idx):
        return given[(j, k, s)][idx] if (j, k, s) in given else default

    cells = [(j, k) for j in range(44) for k in range(3) if active(j, k)]
    lit = {}
    for (j, k) in cells:
        tot = Fraction(0)
        for s in range(3):
            for idx, q in enumerate(SHAPES):
                if eligible_s(n, j, s, k, q):
                    tot += mult(n, q) * cost_s(n, j, s, k, q) * W(j, k, s, idx)
        lit[(j, k)] = tot

    files = []

    def emit(name, imports, body):
        p = os.path.join(out, name + ".lean")
        with open(p, "w") as f:
            f.write("".join(f"import {m}\n" for m in imports))
            f.write(HEADER_T.format(NS=NS, P=P) + body + FOOTER_T.format(NS=NS, P=P))
        files.append(name)

    if opts.get("--light"):
        light_emit(out, P, I, n, cells, lit, given, default, tables, per, opts, files)
        return

    # table chunks
    tab_mods = []
    if tables:
        keys = [(j, k, s) for (j, k) in cells for s in range(3)]
        chunk = max(1, per * 3)
        for c in range(0, len(keys), chunk):
            name = f"{P}Tab{c // chunk}"
            body = ""
            for (j, k, s) in keys[c:c + chunk]:
                vals = ", ".join(lean_q(W(j, k, s, idx)) for idx in range(510))
                body += f"def tab_{j}_{k}_{s} : List ℚ := [{vals}]\n\n"
            emit(name, ["Uniform2754ChainThreeLabelFold"], body)
            tab_mods.append(name)

    # caps, inner, literals
    body = """/-- Index of a shape in the caps tables: per e, the empty shape, then (i, x). -/
def shapeBase : ℕ → ℕ
  | 0 => 0
  | 1 => 265
  | 2 => 401
  | _ => 472

def shapeIdx : Shape → ℕ
  | ⟨e, none⟩ => shapeBase e.val
  | ⟨e, some ⟨i,x⟩⟩ => shapeBase e.val + 1 + (i.val + (2^i.val/2 - 1)) + x.val

"""
    if tables:
        arms = "".join(f"  | {j}, {k}, {s} => tab_{j}_{k}_{s}\n"
                       for (j, k) in cells for s in range(3))
        body += f"""def tabFor : ℕ → ℕ → ℕ → List ℚ
{arms}  | _, _, _ => []

def capsW : ShapeCaps := fun _ j k s q =>
  (tabFor j.val k.val s.val).getD (shapeIdx q) {lean_q(default)}

"""
    else:
        body += f"def capsW : ShapeCaps := fun _ _ _ _ _ => {lean_q(default)}\n\n"
    arms = "".join(f"  | {j}, {k} => {lean_q(lit[(j, k)])}\n" for (j, k) in cells)
    body += f"""/-- The shape sum inside `shapeSubtotal`. -/
def inner (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) : ℚ :=
  ∑ s : Fin 3, ∑ q : Shape, mult (i.val+4) q *
    (costS (i.val+4) j s hj k q * (if eligibleS (i.val+4) j s k q then W i j k s q else 0))

/-- Values of `inner capsW {I}` computed by the generator; each is checked by the kernel. -/
def lit : ℕ → ℕ → ℚ
{arms}  | _, _ => 0
"""
    caps_mod = f"{P}Caps"
    emit(caps_mod, tab_mods or ["Uniform2754ChainThreeLabelFold"], body)

    # cells
    cell_mods = []
    for c in range(0, len(cells), per):
        name = f"{P}Cell{c // per}"
        body = ""
        for (j, k) in cells[c:c + per]:
            body += (f"theorem cell_{j}_{k} : inner capsW {I} ⟨{j},by decide⟩ {k} (by decide) = "
                     f"lit {j} {k} := by\n  decide +kernel\n\n")
        emit(name, [caps_mod], body)
        cell_mods.append(name)

    # row
    exacts = []
    for j in range(44):
        for k in range(3):
            exacts.append(f"fun _ => cell_{j}_{k}" if active(j, k)
                          else "fun h => absurd h (by decide)")
    exacts_txt = ",\n    ".join(exacts)
    body = f"""def G (j : Fin 44) (k : Fin 3) : ℚ :=
  if active j k then max 0 (weight {I} k * ((({I} : Fin 25).val+4).descFactorial 3 * lit j.val k.val) -
    tripleCell {I} j k) else 0

theorem innerLit : ∀ j k (h : active j k), inner capsW {I} j k h.1.2 = lit j.val k.val := by
  intro j k
  fin_cases j <;> fin_cases k
  exacts [{exacts_txt}]

theorem overrunLit (j : Fin 44) (k : Fin 3) : shapeOverrun capsW {I} j k = G j k := by
  unfold shapeOverrun G
  by_cases h : active j k
  · rw [dif_pos h, if_pos h, ← innerLit j k h]
    rfl
  · rw [dif_neg h, if_neg h]

theorem rowValue : (∑ j, ∑ k, shapeOverrun capsW {I} j k) = ∑ j, ∑ k, G j k :=
  sum_congr rfl fun j _ => sum_congr rfl fun k _ => overrunLit j k

#print axioms rowValue
"""
    if not opts.get("--no-bound"):
        body += f"""
theorem rowCheck : (∑ j, ∑ k, G j k) ≤ (reserveTicks {I} : ℚ)/2^32 + ∑ k, debit {I} k := by
  decide +kernel

/-- Row {I} of `bound` in `byGrid`, at U := lift (liftShape capsW). -/
theorem row : (∑ j, ∑ k, overrun (lift (liftShape capsW)) {I} j k) ≤
    (reserveTicks {I} : ℚ)/2^32 + ∑ k, debit {I} k :=
  shapeRow capsW {I} (by rw [rowValue]; exact rowCheck)

#print axioms row
"""
    emit(P, cell_mods, body)
    print(f"row {I} (n = {n}): {len(cells)} active cells, {len(cell_mods)} cell files,"
          f" {len(tab_mods)} table files, tables={tables}")
    for f in files:
        print(f"wrote {os.path.join(out, f + '.lean')}")


LIGHT_HEAD = """set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ThreeRowCore
namespace {P}
"""
LIGHT_FOOT = """end {P}
end ThreeRowCore
"""


def light_emit(out, P, I, n, cells, lit, given, default, tables, per, opts, files):
    """Cells and caps on Uniform2754ChainThreeRowCore only (no Mathlib); the row
    module applies `rowOfCore` from Uniform2754ChainThreeRowBridge."""
    def write(name, imports, body, head=LIGHT_HEAD, foot=LIGHT_FOOT):
        with open(os.path.join(out, name + ".lean"), "w") as f:
            f.write("".join(f"import {m}\n" for m in imports))
            f.write(head.format(P=P, NS=NS) + body + foot.format(P=P, NS=NS))
        files.append(name)

    def W(j, k, s, idx):
        return given[(j, k, s)][idx] if (j, k, s) in given else default

    tab_mods = []
    if tables:
        keys = [(j, k, s) for (j, k) in cells for s in range(3)]
        chunk = max(1, per * 3)
        for c in range(0, len(keys), chunk):
            name = f"{P}Tab{c // chunk}"
            body = ""
            for (j, k, s) in keys[c:c + chunk]:
                vals = ", ".join(lean_q(W(j, k, s, idx)).replace("ℚ", "Rat") for idx in range(510))
                body += f"def tab_{j}_{k}_{s} : List Rat := [{vals}]\n\n"
            write(name, ["Uniform2754ChainThreeRowCore"], body)
            tab_mods.append(name)
    body = """/-- Index of a shape on natural coordinates, the order of the caps tables. -/
def shapeBase : Nat → Nat
  | 0 => 0
  | 1 => 265
  | 2 => 401
  | _ => 472

def idx (e : Nat) : Option (Nat × Nat) → Nat
  | none => shapeBase e
  | some (i,x) => shapeBase e + 1 + (i + (2^i/2 - 1)) + x

"""
    dflt = lean_q(default).replace("ℚ", "Rat")
    if tables:
        arms = "".join(f"  | {j}, {k}, {s} => tab_{j}_{k}_{s}\n" for (j, k) in cells for s in range(3))
        body += f"""def tabFor : Nat → Nat → Nat → List Rat
{arms}  | _, _, _ => []

def caps : CapsL := fun j k s e m => (tabFor j k s).getD (idx e m) {dflt}

"""
    else:
        body += f"def caps : CapsL := fun _ _ _ _ _ => {dflt}\n\n"
    arms = "".join(f"  | {j}, {k} => {lean_q(lit[(j, k)]).replace('ℚ', 'Rat')}\n" for (j, k) in cells)
    body += f"""/-- Values of `innerL caps {n} j k` computed by the generator; each is checked by the kernel. -/
def lit : Nat → Nat → Rat
{arms}  | _, _ => 0
"""
    caps_mod = f"{P}Caps"
    write(caps_mod, tab_mods or ["Uniform2754ChainThreeRowCore"], body)
    cell_mods = []
    for c in range(0, len(cells), per):
        name = f"{P}Cell{c // per}"
        body = "".join(f"theorem cell_{j}_{k} : innerL caps {n} {j} {k} = lit {j} {k} := by\n  decide +kernel\n\n"
                       for (j, k) in cells[c:c + per])
        write(name, [caps_mod], body)
        cell_mods.append(name)
    exacts = ",\n    ".join((f"fun _ => ThreeRowCore.{P}.cell_{j}_{k}" if active(j, k) else "fun h => absurd h (by decide)")
                            for j in range(44) for k in range(3))
    row_head = HEADER_T.format(NS=NS, P=P)
    body = f"""theorem cellsCore : ∀ (j : Fin 44) (k : Fin 3), active j k →
    ThreeRowCore.innerL ThreeRowCore.{P}.caps (({I} : Fin 25).val+4) j.val k.val = ThreeRowCore.{P}.lit j.val k.val := by
  intro j k
  fin_cases j <;> fin_cases k
  exacts [{exacts}]
"""
    if not opts.get("--no-bound"):
        body += f"""
theorem rowCheck : (∑ j, ∑ k, if active j k then
    max 0 (weight {I} k * ((({I} : Fin 25).val+4).descFactorial 3 * ThreeRowCore.{P}.lit j.val k.val) - tripleCell {I} j k)
    else 0) ≤ (reserveTicks {I} : ℚ)/2^32 + ∑ k, debit {I} k := by
  decide +kernel

/-- Row {I} of `bound` in `byGrid`, at U := lift (liftShape (capsOf ThreeRowCore.{P}.caps)). -/
theorem row : (∑ j, ∑ k, overrun (lift (liftShape (capsOf ThreeRowCore.{P}.caps))) {I} j k) ≤
    (reserveTicks {I} : ℚ)/2^32 + ∑ k, debit {I} k :=
  rowOfCore ThreeRowCore.{P}.caps {I} ThreeRowCore.{P}.lit cellsCore rowCheck

#print axioms row
"""
    write(P, ["Uniform2754ChainThreeRowBridge"] + cell_mods, body, head=row_head,
          foot=FOOTER_T)
    print(f"light: row {I} (n = {n}): {len(cells)} active cells, {len(cell_mods)} cell files,"
          f" {len(tab_mods)} table files, tables={tables}")
    for f in files:
        print(f"wrote {os.path.join(out, f + '.lean')}")


if __name__ == "__main__":
    main(sys.argv[1:])
