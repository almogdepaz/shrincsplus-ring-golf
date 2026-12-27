import Uniform2752FinalPProductEBank
import Alias29Alphabet
import Alias29BinMass

/-!
Statement and proofs; built by the lead before landing.

New module (port of carbon-a1 `Uniform2752FinalPProductRanksDefsV2`, restructured for chunked kernel
checks). Computable definitions only, no theorems. The sparse-polynomial rank-group check of
`docs/reduction/Uniform2754WorkerThreeRankStep.md` §3-§4 against `sharedEBank`:
* `buildCum4`/`getCum4`: the 4D cumulative word-count tree; `cornersAt sh x0`: the nonzero 4D
  difference corners with first coordinate `x0` (`buildCornersC sh` is their concatenation over
  `x0 < shapeCap sh + 2`);
* `accumStep`/`accumInit`: one corner's contribution to the per-basis center-count towers of
  total and send-shifted polynomials (`accumCornersC` folds it over `buildCornersC`);
* `checkFromAcc sh m kLo kHi acc`: the per-group prefix comparison with `sharedEBank`
  (`checkOneGroup`) for `k ∈ kLo..kHi` on an accumulator; `checkShapeSliceC` applies it to
  `accumCornersC`.
The split lets a certificate check `cornersAt` per `x0` and the fold in chunks against literal
intermediate accumulators, joined by `List.foldl_append`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-- Base `2^224` packing radix for the 16 non-flat send-shifted rank bins `β ∈ 0..15`. -/
def uBaseNat : ℕ := 1 <<< 224
def uMaskNat : ℕ := (1 <<< 224) - 1
def uBase : ℤ := (uBaseNat : ℤ)

/-- Packed alphabet integer for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeWord : ℕ → ℕ
  | 0 => _root_.Alias29.Alphabet.top
  | 1 | 2 => _root_.Alias29.Alphabet.second
  | 4 => _root_.Alias29.Alphabet.middle
  | _ => _root_.Alias29.Alphabet.last

/-- Word count `N = Paths.radix b` for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeRadix : ℕ → ℕ
  | 0 | 1 | 2 => 255
  | 4 => 1445
  | _ => 2025

/-- Maximum digit `Paths.cap b` for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeCap : ℕ → ℕ
  | 0 => 7
  | 1 | 2 => 6
  | 4 => 8
  | _ => 7

/-- First eligible noncentral activation slot `starts u b` for shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeStart : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | _ => 0

/-- Peel `n` 16-bit words from `val` in `O(n)` shifts. -/
def peelWords : ℕ → ℕ → List ℕ
  | _, 0 => []
  | val, n + 1 => (val &&& 0xffff) :: peelWords (val >>> 16) n

/-! ### 4D Strict Cumulative Word-Count Tree (`Option`/`List`, Pure Structural Recursion) -/

def addOpt {α : Type} (add : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some x, some y => some (add x y)

def addList {α : Type} (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: addList add xs ys

def scanCum {α : Type} (add : α → α → α) (acc : Option α) :
    List (Option α) → List (Option α)
  | [] => [acc]
  | x :: xs => acc :: scanCum add (addOpt add acc x) xs

def buildCumStep {α : Type} (cap shift : ℕ)
    (buildSub : List ℕ → Option α) (addSub : α → α → α)
    (ws : List ℕ) : Option (List (Option α)) :=
  if ws.isEmpty then none
  else
    let subs := (List.range (cap + 1)).map fun v =>
      buildSub (ws.filter fun w => ((w >>> shift) &&& 15) == v)
    some (scanCum addSub none subs)

def getCumStep {α : Type} (getSub : Option α → ℕ)
    (t : Option (List (Option α))) (x : ℕ) : ℕ :=
  match t with
  | none => 0
  | some rows => getSub (rows.getD x none)

abbrev Cum1 := List (Option ℕ)
abbrev Cum2 := List (Option Cum1)
abbrev Cum3 := List (Option Cum2)
abbrev Cum4 := Option (List (Option Cum3))

def buildCum0 (ws : List ℕ) : Option ℕ :=
  if ws.isEmpty then none else some ws.length

def addCum1 : Cum1 → Cum1 → Cum1 := addList (addOpt (· + ·))
def addCum2 : Cum2 → Cum2 → Cum2 := addList (addOpt addCum1)
def addCum3 : Cum3 → Cum3 → Cum3 := addList (addOpt addCum2)

def buildCumL3 (cap : ℕ) : List ℕ → Option Cum1 :=
  buildCumStep cap 12 buildCum0 (· + ·)

def buildCumL2 (cap : ℕ) : List ℕ → Option Cum2 :=
  buildCumStep cap 8 (buildCumL3 cap) addCum1

def buildCumL1 (cap : ℕ) : List ℕ → Option Cum3 :=
  buildCumStep cap 4 (buildCumL2 cap) addCum2

def buildCum4 (cap : ℕ) : List ℕ → Cum4 :=
  buildCumStep cap 0 (buildCumL1 cap) addCum3

def getCum0 : Option ℕ → ℕ
  | none => 0
  | some n => n

def getCum4 (ct : Cum4) (x0 x1 x2 x3 : ℕ) : ℕ :=
  getCumStep
    (fun t1 => getCumStep
      (fun t2 => getCumStep
        (fun t3 => getCumStep getCum0 t3 x3) t2 x2) t1 x1) ct x0

/-! ### Base-`2^224` Dyadic Hat Bank and 4 Separated 1D Forward Differences -/

def hatPackedNat (N f : ℕ) : ℕ :=
  (List.range 12).foldl
    (fun acc b => acc + Short2755.Primary.RootGame.Alias29.bin N f b * (uBaseNat ^ b)) 0

def buildHatBank (N : ℕ) : NatBank :=
  NatBank.build (fun f => if f ≤ N then hatPackedNat N f else 0) 11 0 1

def diff1D {α : Type} (sub : α → α → α) (zero : α) : List α → List α
  | [] => []
  | x :: rest =>
      match rest with
      | [] => [sub x zero]
      | y :: _ => sub x y :: diff1D sub zero rest

def subPair (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)
def subList1 : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ) := addList subPair
def subList2 : List (List (ℤ × ℤ)) → List (List (ℤ × ℤ)) → List (List (ℤ × ℤ)) :=
  addList subList1
def subList3 :
    List (List (List (ℤ × ℤ))) → List (List (List (ℤ × ℤ))) → List (List (List (ℤ × ℤ))) :=
  addList subList2

/-- Nonzero 4D difference corner carrying its signed `(cs, cf)` weights, full-slot flags,
    and the 10 contiguous strict window counts `C(lo, hi)` (`0 ≤ lo < hi ≤ 4`). -/
structure Corner where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  cs : ℤ
  cf : ℤ
  f0 : Bool
  f1 : Bool
  f2 : Bool
  f3 : Bool
  c01 : ℕ
  c02 : ℕ
  c03 : ℕ
  c04 : ℕ
  c12 : ℕ
  c13 : ℕ
  c14 : ℕ
  c23 : ℕ
  c24 : ℕ
  c34 : ℕ
deriving DecidableEq, Lean.ToExpr

def buildCorners (sh : ℕ) : List Corner :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let T := cap + 1
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  let g0 : List (List (List (List (ℤ × ℤ)))) :=
    (List.range L).map fun x0 =>
      (List.range L).map fun x1 =>
        (List.range L).map fun x2 =>
          (List.range L).map fun x3 =>
            let f := getCum4 ct x0 x1 x2 x3
            (((2048 * f : ℕ) : ℤ), ((hBank.get f : ℕ) : ℤ))
  let z1 : List (ℤ × ℤ) := List.replicate L (0, 0)
  let z2 : List (List (ℤ × ℤ)) := List.replicate L z1
  let z3 : List (List (List (ℤ × ℤ))) := List.replicate L z2
  let g1 := g0.map fun p3 => p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1
  let g2 := g1.map fun p3 => p3.map fun p2 => diff1D subList1 z1 p2
  let g3 := g2.map fun p3 => diff1D subList2 z2 p3
  let g4 := diff1D subList3 z3 g3
  (List.range L).flatMap fun x0 =>
    let cube := g4.getD x0 []
    (List.range L).flatMap fun x1 =>
      let plane := cube.getD x1 []
      (List.range L).flatMap fun x2 =>
        let row := plane.getD x2 []
        (List.range L).foldr (fun x3 acc =>
          let pr := row.getD x3 (0, 0)
          if pr.1 == 0 && pr.2 == 0 then acc
          else
            { x0 := x0, x1 := x1, x2 := x2, x3 := x3,
              cs := pr.1, cf := pr.2,
              f0 := x0 == T, f1 := x1 == T, f2 := x2 == T, f3 := x3 == T,
              c01 := getCum4 ct x0 T T T,
              c02 := getCum4 ct x0 x1 T T,
              c03 := getCum4 ct x0 x1 x2 T,
              c04 := getCum4 ct x0 x1 x2 x3,
              c12 := getCum4 ct T x1 T T,
              c13 := getCum4 ct T x1 x2 T,
              c14 := getCum4 ct T x1 x2 x3,
              c23 := getCum4 ct T T x2 T,
              c24 := getCum4 ct T T x2 x3,
              c34 := getCum4 ct T T T x3 } :: acc) []

/-- Row `x0` of the corner grid `g0` of `buildCorners`. -/
def g0Row (sh x0 : ℕ) : List (List (List (ℤ × ℤ))) :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  (List.range L).map fun x1 =>
    (List.range L).map fun x2 =>
      (List.range L).map fun x3 =>
        let f := getCum4 ct x0 x1 x2 x3
        (((2048 * f : ℕ) : ℤ), ((hBank.get f : ℕ) : ℤ))

/-- The three inner forward differences of one grid row, in the order of `buildCorners`. -/
def rowDiff3 (sh : ℕ) (p3 : List (List (List (ℤ × ℤ)))) : List (List (List (ℤ × ℤ))) :=
  let L := shapeCap sh + 2
  let z1 : List (ℤ × ℤ) := List.replicate L (0, 0)
  let z2 : List (List (ℤ × ℤ)) := List.replicate L z1
  diff1D subList2 z2 ((p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1).map
    fun p2 => diff1D subList1 z1 p2)

/-- The `x0` cube of the 4D difference grid of `buildCorners`, from rows `x0` and `x0 + 1`. -/
def cubeAt (sh x0 : ℕ) : List (List (List (ℤ × ℤ))) :=
  let L := shapeCap sh + 2
  let z3 : List (List (List (ℤ × ℤ))) :=
    List.replicate L (List.replicate L (List.replicate L (0, 0)))
  subList3 (rowDiff3 sh (g0Row sh x0)) (if x0 + 1 < L then rowDiff3 sh (g0Row sh (x0 + 1)) else z3)

/-- The nonzero corners of one cube, as in the body of `buildCorners`. -/
def cornersOfCube (sh x0 : ℕ) (cube : List (List (List (ℤ × ℤ)))) : List Corner :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let T := cap + 1
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  (List.range L).flatMap fun x1 =>
    let plane := cube.getD x1 []
    (List.range L).flatMap fun x2 =>
      let row := plane.getD x2 []
      (List.range L).foldr (fun x3 acc =>
        let pr := row.getD x3 (0, 0)
        if pr.1 == 0 && pr.2 == 0 then acc
        else
          { x0 := x0, x1 := x1, x2 := x2, x3 := x3,
            cs := pr.1, cf := pr.2,
            f0 := x0 == T, f1 := x1 == T, f2 := x2 == T, f3 := x3 == T,
            c01 := getCum4 ct x0 T T T,
            c02 := getCum4 ct x0 x1 T T,
            c03 := getCum4 ct x0 x1 x2 T,
            c04 := getCum4 ct x0 x1 x2 x3,
            c12 := getCum4 ct T x1 T T,
            c13 := getCum4 ct T x1 x2 T,
            c14 := getCum4 ct T x1 x2 x3,
            c23 := getCum4 ct T T x2 T,
            c24 := getCum4 ct T T x2 x3,
            c34 := getCum4 ct T T T x3 } :: acc) []

/-- The corners of `buildCorners sh` with first coordinate `x0`. -/
def cornersAt (sh x0 : ℕ) : List Corner := cornersOfCube sh x0 (cubeAt sh x0)

/-- The corner list as the concatenation of its `x0` slices. -/
def buildCornersC (sh : ℕ) : List Corner :=
  (List.range (shapeCap sh + 2)).flatMap (cornersAt sh)

/-! ### Sparse `(16 * a + b, coeff)` Polynomial Arithmetic (100% Structural `Nat.rec`) -/

abbrev PolyAB := List (ℕ × ℤ)

def mergeAddFuel : ℕ → PolyAB → PolyAB → PolyAB
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs =>
      if ka < kb then
        (ka, va) :: mergeAddFuel fuel ps ((kb, vb) :: qs)
      else if kb < ka then
        (kb, vb) :: mergeAddFuel fuel ((ka, va) :: ps) qs
      else
        let s := va + vb
        if s == 0 then mergeAddFuel fuel ps qs
        else (ka, s) :: mergeAddFuel fuel ps qs

def mergeAddPoly (p q : PolyAB) : PolyAB :=
  mergeAddFuel (p.length + q.length) p q

def scalePoly (c : ℤ) (p : PolyAB) : PolyAB :=
  if c == 0 then [] else p.map fun kv => (kv.1, kv.2 * c)

def shiftScalePoly (d : ℕ) (c : ℤ) (p : PolyAB) : PolyAB :=
  if c == 0 then [] else p.map fun kv => (kv.1 + d, kv.2 * c)

def mulTri (p : PolyAB) (c10 c01 c00 : ℤ) : PolyAB :=
  mergeAddPoly
    (mergeAddPoly (scalePoly c00 p) (shiftScalePoly 1 c01 p))
    (shiftScalePoly 16 c10 p)

def powTri : ℕ → ℤ → ℤ → ℤ → PolyAB → PolyAB
  | 0, _, _, _, p => p
  | n + 1, c10, c01, c00, p => powTri n c10 c01 c00 (mulTri p c10 c01 c00)

/-! ### 4-Slot Basis Trinomials `(long10, short01, surv00)` at One Corner and Mask -/

def slotPolysCorner (N start : ℕ) (pt : Corner) (mask : ℕ) (zVal : ℤ) :
    (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) ×
      ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  let c10 : ℤ :=
    (if pt.f1 && ((mask &&& 2) == 0) then ((4 * pt.c01 : ℕ) : ℤ) else 0) +
    (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c02 : ℕ) : ℤ) else 0) +
    (if pt.f3 && ((mask &&& 14) == 0) then (pt.c03 : ℤ) else 0)
  let c01 : ℤ := if pt.f0 then ((8 * N : ℕ) : ℤ) else 0
  let c00 : ℤ := if (mask &&& 14) == 0 then (pt.c04 : ℤ) else 0
  let s0 : ℤ × ℤ × ℤ :=
    if start ≤ 0 then
      ((if pt.f1 && ((mask &&& 2) == 0) then ((4 * N : ℕ) : ℤ) else 0) +
       (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c12 : ℕ) : ℤ) else 0) +
       (if pt.f3 && ((mask &&& 14) == 0) then (pt.c13 : ℤ) else 0),
       (if pt.f0 then ((8 * N : ℕ) : ℤ) else 0) + ((8 * pt.c01 : ℕ) : ℤ) * zVal,
       if (mask &&& 14) == 0 then (pt.c14 : ℤ) else 0)
    else (0, 0, 0)
  let s1 : ℤ × ℤ × ℤ :=
    if start ≤ 1 then
      ((if pt.f1 then ((8 * N : ℕ) : ℤ) else 0) +
       (if pt.f2 && ((mask &&& 4) == 0) then ((4 * N : ℕ) : ℤ) else 0) +
       (if pt.f3 && ((mask &&& 12) == 0) then ((2 * pt.c23 : ℕ) : ℤ) else 0),
       ((8 * pt.c12 : ℕ) : ℤ) * zVal,
       if (mask &&& 12) == 0 then ((2 * pt.c24 : ℕ) : ℤ) else 0)
    else (0, 0, 0)
  let s2 : ℤ × ℤ × ℤ :=
    if start ≤ 2 then
      ((if pt.f2 then ((8 * N : ℕ) : ℤ) else 0) +
       (if pt.f3 && ((mask &&& 8) == 0) then ((4 * N : ℕ) : ℤ) else 0) +
       ((8 * pt.c23 : ℕ) : ℤ) * zVal,
       0,
       if (mask &&& 8) == 0 then ((4 * pt.c34 : ℕ) : ℤ) else 0)
    else (0, 0, 0)
  let s3 : ℤ × ℤ × ℤ :=
    if start ≤ 3 then
      ((if pt.f3 then ((8 * N : ℕ) : ℤ) else 0) + ((8 * pt.c34 : ℕ) : ℤ) * zVal,
       0,
       ((8 * N : ℕ) : ℤ))
    else (0, 0, 0)
  let f10 := s0.1 + s1.1 + s2.1 + s3.1
  let f01 := s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1
  let f00 := s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2
  ((c10, c01, c00), (f10, f01, f00), (s0, s1, s2, s3))

/-! ### Center-Count `k`-Towers (`k ∈ kLo..kHi`) Across 1 or 5 Slot Bases -/

def buildTotKTower (c : ℤ × ℤ × ℤ) (cs : ℤ) (kLo : ℕ) :
    ℕ → ℕ → PolyAB → List PolyAB
  | 0, kCur, poly =>
      if kLo ≤ kCur then [scalePoly cs poly] else []
  | rem + 1, kCur, poly =>
      let rest := buildTotKTower c cs kLo rem (kCur + 1) (mulTri poly c.1 c.2.1 c.2.2)
      if kLo ≤ kCur then scalePoly cs poly :: rest else rest

def filterActiveAB (km : ℕ) (sgn : ℤ) (p : PolyAB) : PolyAB :=
  p.foldr (fun kv acc =>
    if (kv.1 >>> 4) + (kv.1 &&& 15) < km then (kv.1, sgn * kv.2) :: acc else acc) []

def buildShfMaskKTower (c : ℤ × ℤ × ℤ) (sgn : ℤ) (targetM kLo : ℕ) :
    ℕ → ℕ → PolyAB → List PolyAB
  | 0, kCur, poly =>
      if kLo ≤ kCur then
        [if kCur == 0 then [] else filterActiveAB (kCur + targetM) sgn poly]
      else []
  | rem + 1, kCur, poly =>
      let rest := buildShfMaskKTower c sgn targetM kLo rem (kCur + 1)
        (mulTri poly c.1 c.2.1 c.2.2)
      if kLo ≤ kCur then
        (if kCur == 0 then [] else filterActiveAB (kCur + targetM) sgn poly) :: rest
      else rest

def addTower : List PolyAB → List PolyAB → List PolyAB :=
  addList mergeAddPoly

def addBasisTowers : List (List PolyAB) → List (List PolyAB) → List (List PolyAB) :=
  addList addTower

def maskSign : ℕ → ℤ
  | 0 | 6 | 10 | 12 => 1
  | _ => -1

def buildBases (useMarked : Bool) (targetM : ℕ) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : List PolyAB :=
  if !useMarked then
    [powTri targetM f.1 f.2.1 f.2.2 [(0, 1)]]
  else
    let ent := powTri (targetM - 1) f.1 f.2.1 f.2.2 [(0, 1)]
    [mulTri ent f.1 f.2.1 f.2.2,
     mulTri ent sl.1.1 sl.1.2.1 sl.1.2.2,
     mulTri ent sl.2.1.1 sl.2.1.2.1 sl.2.1.2.2,
     mulTri ent sl.2.2.1.1 sl.2.2.1.2.1 sl.2.2.1.2.2,
     mulTri ent sl.2.2.2.1 sl.2.2.2.2.1 sl.2.2.2.2.2]

def accumStep (sh targetM kLo kHi : ℕ) (acc : List (List PolyAB) × List (List PolyAB))
    (pt : Corner) : List (List PolyAB) × List (List PolyAB) :=
  let N := shapeRadix sh
  let st := shapeStart sh
  let masks : List ℕ := if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let numBases := if useMarked then 5 else 1
  let emptyTower : List PolyAB := List.replicate (kHi + 1 - kLo) []
  let initBases : List (List PolyAB) := List.replicate numBases emptyTower
  let tot' :=
    if pt.cs == 0 then acc.1
    else
      let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
      let bs1 := buildBases useMarked targetM f1 sl1
      let tw1 := bs1.map fun p0 => buildTotKTower c1 pt.cs kLo kHi 0 p0
      addBasisTowers acc.1 tw1
  let shf' :=
    if pt.cf == 0 || kHi == 0 then acc.2
    else
      let ptMasks := masks.foldl (fun mAcc mask =>
        let sgn := maskSign mask
        let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
        let bsU := buildBases useMarked targetM fU slU
        let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
        addBasisTowers mAcc twU) initBases
      let scaled := ptMasks.map fun tw => tw.map (scalePoly pt.cf)
      addBasisTowers acc.2 scaled
  (tot', shf')

def accumInit (sh targetM kLo kHi : ℕ) : List (List PolyAB) × List (List PolyAB) :=
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let numBases := if useMarked then 5 else 1
  let emptyTower : List PolyAB := List.replicate (kHi + 1 - kLo) []
  (List.replicate numBases emptyTower, List.replicate numBases emptyTower)

def accumCorners (sh targetM kLo kHi : ℕ) :
    List (List PolyAB) × List (List PolyAB) :=
  let N := shapeRadix sh
  let st := shapeStart sh
  let pts := buildCorners sh
  let masks : List ℕ := if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let emptyTower : List PolyAB := List.replicate (kHi + 1 - kLo) []
  let numBases := if useMarked then 5 else 1
  let initBases : List (List PolyAB) := List.replicate numBases emptyTower
  pts.foldl (fun (acc : List (List PolyAB) × List (List PolyAB)) pt =>
    let tot' :=
      if pt.cs == 0 then acc.1
      else
        let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
        let bs1 := buildBases useMarked targetM f1 sl1
        let tw1 := bs1.map fun p0 => buildTotKTower c1 pt.cs kLo kHi 0 p0
        addBasisTowers acc.1 tw1
    let shf' :=
      if pt.cf == 0 || kHi == 0 then acc.2
      else
        let ptMasks := masks.foldl (fun mAcc mask =>
          let sgn := maskSign mask
          let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
          let bsU := buildBases useMarked targetM fU slU
          let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
          addBasisTowers mAcc twU) initBases
        let scaled := ptMasks.map fun tw => tw.map (scalePoly pt.cf)
        addBasisTowers acc.2 scaled
    (tot', shf')) (initBases, initBases)

/-! ### Role Reconstruction, Base-`2^224` Unpacking, Fresh-Peak `max`, and `sharedEBank` Check -/

def roleRates : ℕ → ℕ × ℕ × ℕ × ℕ
  | 1 => (2, 1, 1, 1)
  | 2 => (4, 2, 1, 1)
  | 3 => (0, 4, 2, 1)
  | 4 => (0, 0, 4, 2)
  | 5 => (0, 0, 0, 4)
  | _ => (1, 1, 1, 1)

def combineRolePoly (rRaw : ℕ) (b0 b1 b2 b3 b4 : PolyAB) : PolyAB :=
  if rRaw == 0 then b0
  else
    let (w0, w1, w2, w3) := roleRates rRaw
    mergeAddPoly
      (mergeAddPoly (scalePoly (w0 : ℤ) b1) (scalePoly (w1 : ℤ) b2))
      (mergeAddPoly (scalePoly (w2 : ℤ) b3) (scalePoly (w3 : ℤ) b4))

def unpackBinsAux : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, rem, acc => if rem == 0 then some acc.reverse else none
  | n + 1, rem, acc => unpackBinsAux n (rem >>> 224) ((rem &&& uMaskNat) :: acc)

def scanPrefAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cur, x :: xs =>
      let next := cur + x
      next :: scanPrefAux next xs

def decodeOneAB (k targetM ab : ℕ) (allBins sVal : ℤ) : Option (List ℕ) :=
  if allBins ≤ 0 then none
  else
    let allNat := allBins.toNat
    if !(decide (allNat < uBaseNat)) then none
    else
      let a := ab >>> 4
      let b := ab &&& 15
      let packed : ℤ := if 0 < k && a + b < k + targetM then sVal else 0
      if packed < 0 then none
      else
        match unpackBinsAux 16 packed.toNat [] with
        | none => none
        | some bins =>
            let sb := bins.sum
            if allNat < sb then none
            else
              let flat := allNat - sb
              some (flat :: scanPrefAux flat bins)

def pairPrefsFuel : ℕ → ℕ → ℕ → PolyAB → PolyAB → Option (List (ℕ × List ℕ))
  | 0, _, _, [], [] => some []
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], [] => some []
  | fuel + 1, k, targetM, [], (kb, vb) :: qs =>
      if 0 < k && (kb >>> 4) + (kb &&& 15) < k + targetM && vb != 0 then none
      else pairPrefsFuel fuel k targetM [] qs
  | fuel + 1, k, targetM, (ka, va) :: ps, [] =>
      if va < 0 then none
      else if va == 0 then pairPrefsFuel fuel k targetM ps []
      else
        match decodeOneAB k targetM ka va 0, pairPrefsFuel fuel k targetM ps [] with
        | some pref, some rest => some ((ka, pref) :: rest)
        | _, _ => none
  | fuel + 1, k, targetM, (ka, va) :: ps, (kb, vb) :: qs =>
      if kb < ka then
        if 0 < k && (kb >>> 4) + (kb &&& 15) < k + targetM && vb != 0 then none
        else pairPrefsFuel fuel k targetM ((ka, va) :: ps) qs
      else if ka < kb then
        if va < 0 then none
        else if va == 0 then pairPrefsFuel fuel k targetM ps ((kb, vb) :: qs)
        else
          match decodeOneAB k targetM ka va 0,
              pairPrefsFuel fuel k targetM ps ((kb, vb) :: qs) with
          | some pref, some rest => some ((ka, pref) :: rest)
          | _, _ => none
      else
        if va < 0 then none
        else if va == 0 then
          if 0 < k && (ka >>> 4) + (ka &&& 15) < k + targetM && vb != 0 then none
          else pairPrefsFuel fuel k targetM ps qs
        else
          match decodeOneAB k targetM ka va vb, pairPrefsFuel fuel k targetM ps qs with
          | some pref, some rest => some ((ka, pref) :: rest)
          | _, _ => none

def pairPrefs (k targetM : ℕ) (tPoly sPoly : PolyAB) : Option (List (ℕ × List ℕ)) :=
  pairPrefsFuel (tPoly.length + sPoly.length) k targetM tPoly sPoly

def mergeMaxPrefFuel :
    ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs =>
      if ka < kb then
        (ka, va) :: mergeMaxPrefFuel fuel ps ((kb, vb) :: qs)
      else if kb < ka then
        (kb, vb) :: mergeMaxPrefFuel fuel ((ka, va) :: ps) qs
      else
        (ka, List.zipWith max va vb) :: mergeMaxPrefFuel fuel ps qs

def mergeMaxPref (p q : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  mergeMaxPrefFuel (p.length + q.length) p q

def sigmaSplitSpec (sh i : ℕ) : List (ℤ × ℕ) × ℕ :=
  if sh == 0 then
    if i == 1 then ([(-4, 1)], 1)
    else if 3 ≤ i then
      let s : ℤ := if i ≤ 4 then -1 else -2
      let pw : ℕ := if i ≤ 4 then 4 else 8
      ([(s, 2 * i - pw), (s + 1, pw - i)], i)
    else ([(0, 1)], 1)
  else ([(0, 1)], 1)

def slotRangeOk (targetM : ℕ) (pref : List ℕ) (sp : List (ℤ × ℕ)) : Bool :=
  (List.range 16).all fun beta =>
    let d := pref.getD (beta + 1) 0 - pref.getD beta 0
    if d == 0 then true
    else
      sp.all fun sw =>
        if sw.2 == 0 then true
        else
          let idx : ℤ := (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1
          decide ((1 : ℤ) ≤ idx) && decide (idx ≤ 20)

def slotWeightAt (targetM : ℕ) (pref : List ℕ) (sp : List (ℤ × ℕ) × ℕ) (idx : ℕ) : ℕ :=
  if idx == 0 then pref.getD 0 0 * sp.2
  else
    (List.range 16).foldl (fun acc beta =>
      let d := pref.getD (beta + 1) 0 - pref.getD beta 0
      if d == 0 then acc
      else
        sp.1.foldl (fun acc2 sw =>
          if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 == (idx : ℤ) then
            acc2 + sw.2 * d
          else acc2) acc) 0

def edgeSlotAt (e : CompactEdge) (idx : ℕ) : ℕ :=
  if idx == 0 then e.flatW else edgeShiftSum e.shifts (idx - 1)

def checkRowAgainstEdges (sh k targetM den : ℕ) (es : List CompactEdge)
    (ab : ℕ) (pref : List ℕ) : Bool :=
  let a := ab >>> 4
  let b := ab &&& 15
  if !((pref.length == 17) && decide (a + b ≤ k + targetM)) then false
  else
    match es.find? (fun e => e.a == a && e.b == b) with
    | none => false
    | some e =>
        let i := k + targetM - a - b
        let sp := sigmaSplitSpec sh i
        slotRangeOk targetM pref sp.1 &&
        ((List.range 21).foldl (fun (st : Bool × ℕ × ℕ) idx =>
          let cP := st.2.1 + slotWeightAt targetM pref sp idx
          let eP := st.2.2 + edgeSlotAt e idx
          (st.1 && decide ((cP <<< 60) ≤ den * sp.2 * eP), cP, eP)) (true, 0, 0)).1

def noDupEdges : List CompactEdge → Bool
  | [] => true
  | e :: es =>
      es.all (fun e' => !(e.a == e'.a && e.b == e'.b)) && noDupEdges es

def checkEdgesWellFormed (es : List CompactEdge) : Bool :=
  noDupEdges es && es.all (fun e => e.shifts.all (fun p => decide (p.1 < 20)))

def getBasisPoly (bases : List (List PolyAB)) (bIdx kIdx : ℕ) : PolyAB :=
  (bases.getD bIdx []).getD kIdx []

def checkOneGroup (sh outR k targetM N : ℕ)
    (totBases shfBases : List (List PolyAB)) (kIdx : ℕ) : Bool :=
  let den := 2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ targetM)
  let es := sharedEBank.get (groupIdx sh outR k targetM)
  if !checkEdgesWellFormed es then false
  else
    let b0t := getBasisPoly totBases 0 kIdx
    let b1t := getBasisPoly totBases 1 kIdx
    let b2t := getBasisPoly totBases 2 kIdx
    let b3t := getBasisPoly totBases 3 kIdx
    let b4t := getBasisPoly totBases 4 kIdx
    let b0s := getBasisPoly shfBases 0 kIdx
    let b1s := getBasisPoly shfBases 1 kIdx
    let b2s := getBasisPoly shfBases 2 kIdx
    let b3s := getBasisPoly shfBases 3 kIdx
    let b4s := getBasisPoly shfBases 4 kIdx
    let optRows : Option (List (ℕ × List ℕ)) :=
      if outR == 0 then
        pairPrefs k targetM b0t b0s
      else if outR == 1 then
        pairPrefs k targetM
          (combineRolePoly 1 b0t b1t b2t b3t b4t)
          (combineRolePoly 1 b0s b1s b2s b3s b4s)
      else
        match pairPrefs k targetM (combineRolePoly 2 b0t b1t b2t b3t b4t)
                (combineRolePoly 2 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 3 b0t b1t b2t b3t b4t)
                (combineRolePoly 3 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 4 b0t b1t b2t b3t b4t)
                (combineRolePoly 4 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 5 b0t b1t b2t b3t b4t)
                (combineRolePoly 5 b0s b1s b2s b3s b4s) with
        | some r2, some r3, some r4, some r5 =>
            some (mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5))
        | _, _, _, _ => none
    match optRows with
    | none => false
    | some rows => rows.all fun pr => checkRowAgainstEdges sh k targetM den es pr.1 pr.2

/-- Master computable slice certificate for shape `sh`, entrant count `targetM`,
    and center counts `k ∈ kLo..kHi` against `sharedEBank`. -/
def checkShapeSlice (sh targetM kLo kHi : ℕ) : Bool :=
  let N := shapeRadix sh
  let (totBases, shfBases) := accumCorners sh targetM kLo kHi
  let outRoles : List ℕ := if sh < 4 || targetM == 0 then [0] else [0, 1, 2]
  (List.range (kHi + 1 - kLo)).all fun kIdx =>
    let k := kLo + kIdx
    outRoles.all fun outR =>
      checkOneGroup sh outR k targetM N totBases shfBases kIdx

/-- The corner fold on the sliced corner list. -/
def accumCornersC (sh targetM kLo kHi : ℕ) : List (List PolyAB) × List (List PolyAB) :=
  (buildCornersC sh).foldl (accumStep sh targetM kLo kHi) (accumInit sh targetM kLo kHi)

/-- The per-group prefix comparison with `sharedEBank` for `k ∈ kLo..kHi` on an accumulator. -/
def checkFromAcc (sh targetM kLo kHi : ℕ) (acc : List (List PolyAB) × List (List PolyAB)) :
    Bool :=
  let N := shapeRadix sh
  let outRoles : List ℕ := if sh < 4 || targetM == 0 then [0] else [0, 1, 2]
  (List.range (kHi + 1 - kLo)).all fun kIdx =>
    let k := kLo + kIdx
    outRoles.all fun outR =>
      checkOneGroup sh outR k targetM N acc.1 acc.2 kIdx

/-- The slice certificate on the sliced corner list. -/
def checkShapeSliceC (sh targetM kLo kHi : ℕ) : Bool :=
  checkFromAcc sh targetM kLo kHi (accumCornersC sh targetM kLo kHi)

end Uniform2754.ChainDetailed.Product.RankCert
