"""Generate the packed rank-certificate modules.

usage:
  python3 -I -B genK.py corners OUTDIR sh P n0,n1,...      (corner counts per x0; piece size P)
  python3 -I -B genK.py slice OUTDIR sh m kLo kHi Bt Bs RUN P n0,n1,...
RUN = most corners per fold theorem (consecutive pieces are grouped up to RUN corners).
Writes Uniform2752FinalPProductRankCertKCorners<sh>.lean or Uniform2752FinalPProductRankCertK_<tag>.lean.
"""
import sys, os
NS = 'Uniform2754.ChainDetailed.Product.RankCert'

def pieces(counts, P):
    out = []
    for x, n in enumerate(counts):
        k = max(1, -(-n // P))
        q, r = divmod(n, k)
        a = 0
        for j in range(k):
            sz = q + (1 if j < r else 0)
            out.append((x, j, a, sz))
            a += sz
    return out

HDR = '''set_option autoImplicit false

namespace {NS}

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
'''

def corners(out, sh, P, counts):
    cm = f'Uniform2752FinalPProductRankCertKCorners{sh}'
    ps = pieces(counts, P)
    L = [f'''import Uniform2752FinalPProductRankCertDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): literal corner pieces `CK_{sh}_x_j` with
`cornersAt {sh} x = CK_{sh}_x_0 ++ CK_{sh}_x_1 ++ ⋯` for every `x < shapeCap {sh} + 2 = {len(counts)}`
(`cornersAtK_{sh}_x`, one kernel check each), pieces of at most {P} corners. Shared by every packed slice
certificate of shape {sh}. -/
''', HDR.format(NS=NS)]
    for x in range(len(counts)):
        mine = [p for p in ps if p[0] == x]
        for (_, j, a, sz) in mine:
            L.append(f'def PCK_{sh}_{x}_{j} : List Corner := ((cornersAt {sh} {x}).drop {a}).take {sz}')
            L.append(f'noncomputable def CK_{sh}_{x}_{j} : List Corner := eval% PCK_{sh}_{x}_{j}')
        rhs = ' ++ '.join(f'CK_{sh}_{x}_{j}' for (_, j, _, _) in mine)
        L.append(f'theorem cornersAtK_{sh}_{x} : cornersAt {sh} {x} = {rhs} := by decide +kernel')
        L.append(f'#print axioms cornersAtK_{sh}_{x}\n')
    L.append(f'end {NS}\n')
    open(os.path.join(out, cm + '.lean'), 'w').write('\n'.join(L))
    return cm

def slice_(out, sh, m, kLo, kHi, Bt, Bs, RUN, P, counts, FPM=12):
    cm = f'Uniform2752FinalPProductRankCertKCorners{sh}'
    tag = f'{sh}_{m}' if kLo == 0 else f'{sh}_{m}_{kLo}_{kHi}'
    sm = f'Uniform2752FinalPProductRankCertK_{tag}'
    dm = sm + '_D'
    ps = pieces(counts, P)
    runs, cur, tot = [], [], 0
    for p in ps:
        if cur and tot + p[3] > RUN:
            runs.append(cur); cur, tot = [], 0
        cur.append(p); tot += p[3]
    runs.append(cur)
    F = 16 * (m + kHi) + 1
    step = (f'stepK (Int.ofNat (2 ^ {Bt})) (Int.ofNat (2 ^ (16 * {Bt}))) (Int.ofNat (2 ^ {Bs})) '
            f'(Int.ofNat (2 ^ (16 * {Bs}))) {sh} {m} {kLo} {kHi}')
    init = f'initK {sh} {m} {kLo} {kHi}'
    S = lambda r: init if r == 0 else f'encS {Bt} {Bs} (SK_{tag}.getD {r - 1} default)'
    name = lambda p: f'CK_{sh}_{p[0]}_{p[1]}'
    pname = lambda p: f'PCK_{sh}_{p[0]}_{p[1]}'
    hdr = HDR.format(NS=NS)
    runlists = ', '.join('(' + ' ++ '.join(pname(p) for p in r) + ')' for r in runs)
    D = f"""import {cm}
import Uniform2752FinalPProductRankCertKDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_{tag}` is the list of packed states (stored decoded, see
`encS`) after each of the {len(runs)} corner runs of the packed certificate for
`checkShapeSlice {sh} {m} {kLo} {kHi}`, made a literal by one `eval%` of a scan. Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_{tag}_r`. -/
{hdr}
def PSK_{tag} : List StoreK :=
  (([{runlists}].scanl
    (fun s c => c.foldl ({step}) s) ({init})).drop 1).map (decS {Bt} {Bs} {F})
noncomputable def SK_{tag} : List StoreK := eval% PSK_{tag}

end {NS}
"""
    open(os.path.join(out, dm + '.lean'), 'w').write(D)
    groups = [list(range(i, min(i + FPM, len(runs)))) for i in range(0, len(runs), FPM)]
    fms = []
    for gi, g in enumerate(groups):
        fm = f'{sm}_F{gi}'
        fms.append(fm)
        body = []
        for r in g:
            run = runs[r]
            lhs = f'({S(r)})'
            for j, p in enumerate(run):
                lhs = f'{name(p)}.foldl ({step}) ({lhs})' if j == 0 else f'{name(p)}.foldl ({step})\n    ({lhs})'
            body.append(f'theorem foldK_{tag}_{r} :\n    {lhs} =\n    {S(r + 1)} := by\n  decide +kernel\n'
                        f'#print axioms foldK_{tag}_{r}\n')
        open(os.path.join(out, fm + '.lean'), 'w').write(f"""import {dm}

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_{tag}_r` for runs r = {g[0]}..{g[-1]} of the packed
certificate for `checkShapeSlice {sh} {m} {kLo} {kHi}`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
{hdr}
""" + '\n'.join(body) + f'\nend {NS}\n')
    NX = len(counts)
    imports = '\n'.join(f'import {fm}' for fm in fms)
    fmlist = ', '.join(f'`{fm}`' for fm in fms)
    last = S(len(runs))
    lst = f'SK_{tag}.getD {len(runs) - 1} default'
    roles = [0] if (sh < 4 or m == 0) else [0, 1, 2]
    groups_ = [(k, r) for k in range(kHi + 1 - kLo) for r in roles]
    glist = ', '.join(f'({k}, {r})' for k, r in groups_)
    gnames = ', '.join(f'grpK_{tag}_{k}_{r}' for k, r in groups_)
    A = f'(finishD {m} {kLo} ({lst}).1)'
    groupthms = '\n'.join(
        f'theorem grpK_{tag}_{k}_{r} :\n    checkOneGroup {sh} {r} ({kLo} + {k}) {m} (shapeRadix {sh}) {A}.1 {A}.2 {k} = true := by\n'
        f'  decide +kernel\n#print axioms grpK_{tag}_{k}_{r}\n' for k, r in groups_)
    open(os.path.join(out, sm + '.lean'), 'w').write(f"""{imports}
import Uniform2752FinalPProductRankCertKStore

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_{tag} : checkShapeSlice {sh} {m} {kLo} {kHi} = true` through the
packed certificate `checkShapeSliceK {Bt} {Bs} {sh} {m} {kLo} {kHi}` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into {len(runs)} runs of corner pieces
(at most {RUN} corners each; pieces in `{cm}`). The packed state after each run is an entry of `SK_{tag}`
(`{dm}`), checked run by run in {fmlist}. `checkK_{tag}` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^{Bt}` and `2·ls < 2^{Bs}`, balanced-digit form, then the accumulator
against `sharedEBank`, one declaration `grpK_{tag}_k_r` per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
{hdr}
set_option simprocs false in
theorem accumK_{tag} : accumCornersK {Bt} {Bs} {sh} {m} {kLo} {kHi} = {last} := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap {sh} + 2) = [{", ".join(map(str, range(NX)))}] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    {", ".join(f"cornersAtK_{sh}_{x}" for x in range(NX))}, List.append_assoc, List.foldl_append]
  rw [{", ".join(f"foldK_{tag}_{r}" for r in range(len(runs)))}]
#print axioms accumK_{tag}

{groupthms}
theorem accK_{tag} : checkFromAcc {sh} {m} {kLo} {kHi} (finishD {m} {kLo} ({lst}).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList {sh} {m} {kLo} {kHi} = [{glist}] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨{gnames}⟩
#print axioms accK_{tag}

theorem checkK_{tag} : checkFromStoreK {Bt} {Bs} {sh} {m} {kLo} {kHi} ({lst}) = true :=
  checkFromStoreK_of {Bt} {Bs} {sh} {m} {kLo} {kHi} _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) accK_{tag}
#print axioms checkK_{tag}

theorem sliceK_{tag} : checkShapeSlice {sh} {m} {kLo} {kHi} = true := by
  refine checkShapeSliceK_sound {Bt} {Bs} {sh} {m} {kLo} {kHi} ?_
  unfold checkShapeSliceK
  rw [accumK_{tag}]
  exact checkFromStoreK_sound {Bt} {Bs} {sh} {m} {kLo} {kHi} _ checkK_{tag}

#print axioms sliceK_{tag}

end {NS}
""")
    return ' '.join([dm] + fms + [sm])

if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'corners':
        print(corners(a[2], int(a[3]), int(a[4]), [int(x) for x in a[5].split(',')]))
    else:
        sh, m, kLo, kHi, Bt, Bs, RUN, P = map(int, a[3:11])
        FPM = int(a[12]) if len(a) > 12 else 12
        print(slice_(a[2], sh, m, kLo, kHi, Bt, Bs, RUN, P, [int(x) for x in a[11].split(',')], FPM))
