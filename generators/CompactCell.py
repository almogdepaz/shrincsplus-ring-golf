"""Compact form of one Product cell's `Uniform2752FinalPProductCell<q>_<u>Step*.lean` modules.

`compact_cell_modules(mods)` rewrites every Step module in `mods` (a dict from repository path to
module bytes, as the emitters of `CandidateProductCells` return it) and returns the new dict; all
other modules are returned unchanged. The emitters apply it, so the committed Step modules are
exactly the emitted ones. `tools/compact_cell.py` is the command-line form.

Same module names, same imports (plus `Uniform2752FinalPProductCellCompact`), same public
declarations with the same statements, same kernel slices. What changes:

* the contract sub-banks `cSub_j_i` (one `eval%` each) become ONE `eval%` bank `cBank_j`, and each
  sub-bank check `cSub_eq_j_i` reads its subtree `cBank_j.nav k i` (same kernel work);
* `cBank_unfold_j`, the `mkBit` trees and `pairBank_mkBit_eq` chains become one
  `PairBank.eq_build_of_navOK` application;
* each slice theorem names its predicate through a file-private `abbrev`;
* each `checkRange_join` chain becomes one `checkRange_of_cuts` application.

Every input line is either consumed by a recognised pattern or copied verbatim; the rewrite
fails on anything it does not understand.
"""
import re

SET0 = "set_option maxHeartbeats 0 in"
SET1 = "set_option maxRecDepth 1000000 in"

re_sub_def = re.compile(
    r"^(private )?def cSub_(\d+)_(\d+) : PairBank := eval% PairBank\.build \((contractLeaf [^)]*)\) (\d+) (\d+) (\d+)$")
re_sub_eq = re.compile(
    r"^(private )?theorem cSub_eq_(\d+)_(\d+) : cSub_(\d+)_(\d+) = PairBank\.build \((contractLeaf [^)]*)\) (\d+) (\d+) (\d+) := by decide \+kernel$")
re_cbank_tree = re.compile(r"^private def cBank_(\d+) : PairBank := \(PairBank\.mkBit .*\)$")
re_unfold = re.compile(r"^private theorem cBank_unfold_(\d+) \(f : ℕ → ℕ × ℕ\) :$")
re_cbank_eq = re.compile(r"^private theorem cBank_(\d+)_eq : cBank_(\d+) =$")
re_slice = re.compile(
    r"^private theorem ((?:step_fast|wf_ok)_\d+|guard_ok)_(\d+) : checkRange (\d+) (\d+) (\(.*\)) = true := by decide \+kernel$")
re_join = re.compile(
    r"^(private )?theorem ((?:step_fast|wf_ok)_\d+|guard_ok) : checkRange 0 (\d+) (\(.*\)) = true :=$")


def short_name(name):
    """`step_fast_3` -> `F3`, `wf_ok_3` -> `W3`, `guard_ok` -> `G`."""
    if name.startswith("step_fast_"):
        return "F" + name[len("step_fast_"):]
    if name.startswith("wf_ok_"):
        return "W" + name[len("wf_ok_"):]
    assert name == "guard_ok"
    return "G"


def compact_file(text, state):
    lines = text.split("\n")
    out = []
    slices = {}  # name -> list of (idx, lo, hi, pred)
    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        # eval% sub-bank definitions (preceded by the two set_option lines)
        if ln == SET0 and i + 2 < n and lines[i + 1] == SET1 and re_sub_def.match(lines[i + 2]):
            m = re_sub_def.match(lines[i + 2])
            priv, j, idx, leaf, d, base, stride = m.groups()
            j, idx, d, base, stride = int(j), int(idx), int(d), int(base), int(stride)
            assert base == idx, (j, idx, base)
            k = stride.bit_length() - 1
            assert 1 << k == stride
            info = state.setdefault(j, {"leaf": leaf, "d": d, "k": k, "stride": stride,
                                        "public": priv is None, "defined": False, "eqs": []})
            assert info["leaf"] == leaf and info["d"] == d and info["k"] == k, j
            if not info["defined"]:
                p = "" if info["public"] else "private "
                out.append(f"/-- Contract leaf function of block `{j}`. -/")
                out.append(f"{p}abbrev cLeaf_{j} : ℕ → ℕ × ℕ := {leaf}")
                out.append(SET0)
                out.append(SET1)
                out.append(f"{p}def cBank_{j} : PairBank := eval% PairBank.build cLeaf_{j} {d + k} 0 1")
                out.append(f"{p}abbrev cN_{j} (i : ℕ) : PairBank := cBank_{j}.nav {k} i")
                out.append(f"{p}abbrev cE_{j} (i : ℕ) : PairBank := PairBank.build cLeaf_{j} {d} i {stride}")
                info["defined"] = True
            i += 3
            continue
        m = re_sub_eq.match(ln)
        if m:
            priv, j, idx, j2, idx2, leaf, d, base, stride = m.groups()
            j, idx = int(j), int(idx)
            assert (j, idx) == (int(j2), int(idx2)) and int(base) == idx
            info = state[j]
            assert info["leaf"] == leaf and info["d"] == int(d) and info["stride"] == int(stride)
            p = "" if priv is None else "private "
            out.append(f"{p}theorem cSub_eq_{j}_{idx} : cN_{j} {idx} = cE_{j} {idx} := by decide +kernel")
            info["eqs"].append(idx)
            i += 1
            continue
        m = re_cbank_tree.match(ln)
        if m:
            j = int(m.group(1))
            assert state[j]["defined"]
            i += 1
            continue  # cBank_j is now the eval% bank itself
        m = re_unfold.match(ln)
        if m:
            i += 2  # statement line + body line
            continue
        m = re_cbank_eq.match(ln)
        if m and int(m.group(1)) in state:
            j = int(m.group(1))
            info = state[j]
            stmt = [ln, lines[i + 1], lines[i + 2]]
            assert lines[i + 2].endswith(":=") and lines[i + 3].startswith("  Eq.trans")
            S = info["stride"]
            assert sorted(info["eqs"]) == list(range(S)), (j, len(info["eqs"]))
            out.extend(stmt)
            out.append(f"  PairBank.eq_build_of_navOK cLeaf_{j} {info['d']} {info['k']} {S} cBank_{j} rfl")
            out.append("    (by decide +kernel)")
            out.append("    ⟨" + ", ".join(f"cSub_eq_{j}_{t}" for t in range(S)) + ", trivial⟩")
            i += 4
            continue
        m = re_slice.match(ln)
        if m:
            name, idx, lo, hi, pred = m.groups()
            lst = slices.setdefault(name, [])
            short = short_name(name)
            if not lst:
                out.append(f"private abbrev P{short} : ℕ → Bool := {pred}")
                out.append(f"private abbrev S{short} (a b : ℕ) : Prop := checkRange a b P{short} = true")
            else:
                assert lst[0][3] == pred
            lst.append((int(idx), int(lo), int(hi), pred))
            out.append(f"private theorem s{short}_{idx} : S{short} {lo} {hi} := by decide +kernel")
            i += 1
            continue
        m = re_join.match(ln)
        if m and i + 1 < n and lines[i + 1].startswith("  (checkRange_join"):
            priv, name, N, pred = m.groups()
            N = int(N)
            lst = slices[name]
            assert [s[0] for s in lst] == list(range(len(lst)))
            prev = 0
            for (_, lo, hi, pr) in lst:
                assert pr == pred and lo == prev and lo <= hi, (name, lo)
                prev = hi
            assert prev == N
            body = lines[i + 1]
            assert body.count("checkRange_join") == len(lst) - 1
            cuts = ", ".join(str(s[2]) for s in lst)
            out.append(ln)
            out.append(f"  checkRange_of_cuts [{cuts}] 0 (by decide)")
            out.append("    ⟨" + ", ".join(f"s{short_name(name)}_{t}" for t in range(len(lst))) + ", trivial⟩")
            i += 2
            continue
        if re.match(r"^private def cBank_\d+ : PairBank := eval% PairBank\.build \(contractLeaf [^)]*\) \d+ 0 1$", ln):
            out.append(ln)  # an unsplit contract bank: already one eval%
            i += 1
            continue
        if "checkRange_join" in ln or "mkBit" in ln or "eval%" in ln:
            raise ValueError(f"unrecognised line {i + 1}: {ln[:200]}")
        out.append(ln)
        i += 1
    return "\n".join(out)



GEN_LINE = "Generated by `python3 -B -m generators.CandidateProductCells`."
COMPACT_LINE = ("Generated by `python3 -B -m generators.CandidateProductCells`, compacted by "
                "`compact_cell.py` (same declarations, same kernel slices).")
STEP_RE = re.compile(r"^src/Uniform2752FinalPProductCell(\d+_\d+)Step[A-Za-z0-9]*\.lean$")


def compact_cell_texts(texts):
    """Compact one cell's Step modules: `texts` maps module name (no `.lean`) to its text."""
    imports = {f: [l.split()[1] for l in t.split("\n") if l.startswith("import ")]
               for f, t in texts.items()}
    order, seen = [], set()

    def visit(f):
        if f in seen or f not in imports:
            return
        seen.add(f)
        for g in imports[f]:
            visit(g)
        order.append(f)

    for f in sorted(texts):
        visit(f)
    state = {}
    out = {}
    for f in order:
        new = compact_file(texts[f], state)
        lines = new.split("\n")
        k = max(t for t, l in enumerate(lines) if l.startswith("import "))
        lines.insert(k + 1, "import Uniform2752FinalPProductCellCompact")
        out[f] = "\n".join(lines).replace(GEN_LINE, COMPACT_LINE)
    return out


def compact_cell_modules(mods):
    """Return `mods` with every cell's Step modules compacted (bytes in, bytes out)."""
    cells = {}
    for rel in mods:
        m = STEP_RE.match(rel)
        if m:
            cells.setdefault(m.group(1), []).append(rel)
    out = dict(mods)
    for label, rels in cells.items():
        texts = {rel[len("src/"):-len(".lean")]: mods[rel].decode("utf-8") for rel in rels}
        for name, txt in compact_cell_texts(texts).items():
            out[f"src/{name}.lean"] = txt.encode("utf-8")
    return out
