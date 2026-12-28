import Alias29Alphabet
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Computable definitions only, no theorems: the part of
`Uniform2752FinalPProductRankCertDefs` and `Uniform2752FinalPProductRankCertKDefs` that the packed
slice certificates evaluate (`Corner`, `slotPolysCorner`, `stepK`, `encS`, `decS`, ...), moved here
unchanged (names, namespace and bodies; `Nat`/`Int` written out) so that the corner-data, state and
fold modules of the certificate import only `Alias29Alphabet`, `Mathlib.Tactic.Eval` and
`Lean.ToExpr` (about 0.6 GB) instead of the `Mathlib` + `sharedEBank` closure (6.7 GB).
`Uniform2752FinalPProductRankCertDefs` and `Uniform2752FinalPProductRankCertKDefs` import it.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 100000

/-- Base `2^224` packing radix for the 16 non-flat send-shifted rank bins `β ∈ 0..15`. -/
def uBaseNat : Nat := 1 <<< 224
def uMaskNat : Nat := (1 <<< 224) - 1
def uBase : Int := (uBaseNat : Int)

/-- Packed alphabet integer for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeWord : Nat → Nat
  | 0 => _root_.Alias29.Alphabet.top
  | 1 | 2 => _root_.Alias29.Alphabet.second
  | 4 => _root_.Alias29.Alphabet.middle
  | _ => _root_.Alias29.Alphabet.last

/-- Word count `N = Paths.radix b` for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeRadix : Nat → Nat
  | 0 | 1 | 2 => 255
  | 4 => 1445
  | _ => 2025

/-- Maximum digit `Paths.cap b` for Product block shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeCap : Nat → Nat
  | 0 => 7
  | 1 | 2 => 6
  | 4 => 8
  | _ => 7

/-- First eligible noncentral activation slot `starts u b` for shape `sh ∈ {0, 1, 2, 4, 5}`. -/
def shapeStart : Nat → Nat
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | _ => 0

def addList {α : Type} (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: addList add xs ys

/-- Nonzero 4D difference corner carrying its signed `(cs, cf)` weights, full-slot flags,
    and the 10 contiguous strict window counts `C(lo, hi)` (`0 ≤ lo < hi ≤ 4`). -/
structure Corner where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  cs : Int
  cf : Int
  f0 : Bool
  f1 : Bool
  f2 : Bool
  f3 : Bool
  c01 : Nat
  c02 : Nat
  c03 : Nat
  c04 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c23 : Nat
  c24 : Nat
  c34 : Nat
deriving DecidableEq, Lean.ToExpr

abbrev PolyAB := List (Nat × Int)

/-! ### 4-Slot Basis Trinomials `(long10, short01, surv00)` at One Corner and Mask -/

def slotPolysCorner (N start : Nat) (pt : Corner) (mask : Nat) (zVal : Int) :
    (Int × Int × Int) × (Int × Int × Int) ×
      ((Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) :=
  let c10 : Int :=
    (if pt.f1 && ((mask &&& 2) == 0) then ((4 * pt.c01 : Nat) : Int) else 0) +
    (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c02 : Nat) : Int) else 0) +
    (if pt.f3 && ((mask &&& 14) == 0) then (pt.c03 : Int) else 0)
  let c01 : Int := if pt.f0 then ((8 * N : Nat) : Int) else 0
  let c00 : Int := if (mask &&& 14) == 0 then (pt.c04 : Int) else 0
  let s0 : Int × Int × Int :=
    if start ≤ 0 then
      ((if pt.f1 && ((mask &&& 2) == 0) then ((4 * N : Nat) : Int) else 0) +
       (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c12 : Nat) : Int) else 0) +
       (if pt.f3 && ((mask &&& 14) == 0) then (pt.c13 : Int) else 0),
       (if pt.f0 then ((8 * N : Nat) : Int) else 0) + ((8 * pt.c01 : Nat) : Int) * zVal,
       if (mask &&& 14) == 0 then (pt.c14 : Int) else 0)
    else (0, 0, 0)
  let s1 : Int × Int × Int :=
    if start ≤ 1 then
      ((if pt.f1 then ((8 * N : Nat) : Int) else 0) +
       (if pt.f2 && ((mask &&& 4) == 0) then ((4 * N : Nat) : Int) else 0) +
       (if pt.f3 && ((mask &&& 12) == 0) then ((2 * pt.c23 : Nat) : Int) else 0),
       ((8 * pt.c12 : Nat) : Int) * zVal,
       if (mask &&& 12) == 0 then ((2 * pt.c24 : Nat) : Int) else 0)
    else (0, 0, 0)
  let s2 : Int × Int × Int :=
    if start ≤ 2 then
      ((if pt.f2 then ((8 * N : Nat) : Int) else 0) +
       (if pt.f3 && ((mask &&& 8) == 0) then ((4 * N : Nat) : Int) else 0) +
       ((8 * pt.c23 : Nat) : Int) * zVal,
       0,
       if (mask &&& 8) == 0 then ((4 * pt.c34 : Nat) : Int) else 0)
    else (0, 0, 0)
  let s3 : Int × Int × Int :=
    if start ≤ 3 then
      ((if pt.f3 then ((8 * N : Nat) : Int) else 0) + ((8 * pt.c34 : Nat) : Int) * zVal,
       0,
       ((8 * N : Nat) : Int))
    else (0, 0, 0)
  let f10 := s0.1 + s1.1 + s2.1 + s3.1
  let f01 := s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1
  let f00 := s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2
  ((c10, c01, c00), (f10, f01, f00), (s0, s1, s2, s3))

def filterActiveAB (km : Nat) (sgn : Int) (p : PolyAB) : PolyAB :=
  p.foldr (fun kv acc =>
    if (kv.1 >>> 4) + (kv.1 &&& 15) < km then (kv.1, sgn * kv.2) :: acc else acc) []

def maskSign : Nat → Int
  | 0 | 6 | 10 | 12 => 1
  | _ => -1

/-- Packed trinomial `c00 + c01·X + c10·X16` for `mulTri p c10 c01 c00`. -/
def triK (X X16 : Int) (c : Int × Int × Int) : Int :=
  Int.add (Int.add c.2.2 (Int.mul c.2.1 X)) (Int.mul c.1 X16)
def powTriK (t : Int) : Nat → Int → Int
  | 0, p => p
  | n + 1, p => powTriK t n (Int.mul p t)
def buildBasesK (X X16 : Int) (useMarked : Bool) (targetM : Nat) (f : Int × Int × Int)
    (sl : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : List Int :=
  if !useMarked then [powTriK (triK X X16 f) targetM 1]
  else
    let ent := powTriK (triK X X16 f) (targetM - 1) 1
    [Int.mul ent (triK X X16 f), Int.mul ent (triK X X16 sl.1), Int.mul ent (triK X X16 sl.2.1),
     Int.mul ent (triK X X16 sl.2.2.1), Int.mul ent (triK X X16 sl.2.2.2)]
def totTowerK (t cs : Int) (kLo : Nat) : Nat → Nat → Int → List Int
  | 0, kCur, p => if kLo ≤ kCur then [Int.mul cs p] else []
  | rem + 1, kCur, p =>
      let rest := totTowerK t cs kLo rem (kCur + 1) (Int.mul p t)
      if kLo ≤ kCur then Int.mul cs p :: rest else rest
def shfTowerK (t sgn : Int) (kLo : Nat) : Nat → Nat → Int → List Int
  | 0, kCur, p => if kLo ≤ kCur then [if kCur == 0 then 0 else Int.mul sgn p] else []
  | rem + 1, kCur, p =>
      let rest := shfTowerK t sgn kLo rem (kCur + 1) (Int.mul p t)
      if kLo ≤ kCur then (if kCur == 0 then 0 else Int.mul sgn p) :: rest else rest
def addTowerK : List Int → List Int → List Int := addList Int.add
def addBasisK : List (List Int) → List (List Int) → List (List Int) := addList addTowerK
abbrev SlotData := (Int × Int × Int) × (Int × Int × Int) ×
  ((Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int))
/-- Add weight `w` to the group of `d`, or start a new group. -/
def addGroup (g : List (Int × SlotData)) (w : Int) (d : SlotData) : List (Int × SlotData) :=
  match g with
  | [] => [(w, d)]
  | (v, e) :: rest => if e = d then (v + w, e) :: rest else (v, e) :: addGroup rest w d
/-- The masks of a corner grouped by equal slot data, with summed signs. -/
def maskGroups (N st : Nat) (pt : Corner) (masks : List Nat) : List (Int × SlotData) :=
  masks.foldl (fun g mask => addGroup g (maskSign mask) (slotPolysCorner N st pt mask uBase)) []
/-- `|c10| + |c01| + |c00|`. -/
def normTri (c : Int × Int × Int) : Nat := c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs
/-- An l1 bound for every basis polynomial of `buildBases useMarked targetM f sl`. -/
def baseBound (useMarked : Bool) (targetM : Nat) (f : Int × Int × Int)
    (sl : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Nat :=
  if !useMarked then normTri f ^ targetM
  else normTri f ^ (targetM - 1) *
    max (normTri f) (max (normTri sl.1) (max (normTri sl.2.1)
      (max (normTri sl.2.2.1) (normTri sl.2.2.2))))
/-- `max 1 ‖c‖ ^ kHi`, a bound for `‖c‖ ^ k` with `k ≤ kHi`. -/
def towerFactor (c : Int × Int × Int) (kHi : Nat) : Nat := (max 1 (normTri c)) ^ kHi
/-- Packed state: (total, send-shifted) accumulators and their l1 bounds. -/
abbrev StK := (List (List Int) × List (List Int)) × (Nat × Nat)
def masksOf (sh targetM : Nat) : List Nat :=
  if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
def useMarkedOf (sh targetM : Nat) : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
/-- Packed total-part towers of one corner, slot data `d` (mask 0, `zVal = 1`). -/
def towersTotK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (cs : Int) (d : SlotData) :
    List (List Int) :=
  (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
    totTowerK (triK X X16 d.1) cs kLo kHi 0 p0
/-- Packed send-shifted towers (unfiltered) of one mask group with summed sign `w`. -/
def towersShfK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (w : Int) (d : SlotData) :
    List (List Int) :=
  (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
    shfTowerK (triK X X16 d.1) w kLo kHi 0 p0
def groupStepK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (M : List (List Int))
    (wd : Int × SlotData) : List (List Int) :=
  if wd.1 == 0 then M else addBasisK M (towersShfK X X16 useMarked targetM kLo kHi wd.1 wd.2)
def groupBound (useMarked : Bool) (targetM kHi : Nat) (a : Nat) (wd : Int × SlotData) : Nat :=
  if wd.1 == 0 then a
  else a + wd.1.natAbs * baseBound useMarked targetM wd.2.2.1 wd.2.2.2 * towerFactor wd.2.1 kHi
def stepK (Xt X16t Xs X16s : Int) (sh targetM kLo kHi : Nat) (s : StK) (pt : Corner) : StK :=
  let N := shapeRadix sh
  let st := shapeStart sh
  let useMarked := useMarkedOf sh targetM
  let numBases := if useMarked then 5 else 1
  let initBases : List (List Int) := List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)
  let d0 := slotPolysCorner N st pt 0 1
  let gs := maskGroups N st pt (masksOf sh targetM)
  let tot' := if pt.cs == 0 then s.1.1
    else addBasisK s.1.1 (towersTotK Xt X16t useMarked targetM kLo kHi pt.cs d0)
  let lt' := if pt.cs == 0 then s.2.1
    else s.2.1 + pt.cs.natAbs * baseBound useMarked targetM d0.2.1 d0.2.2 * towerFactor d0.1 kHi
  let shf' := if pt.cf == 0 || kHi == 0 then s.1.2
    else addBasisK s.1.2 ((gs.foldl (groupStepK Xs X16s useMarked targetM kLo kHi) initBases).map
      fun tw => tw.map (Int.mul pt.cf))
  let ls' := if pt.cf == 0 || kHi == 0 then s.2.2
    else s.2.2 + pt.cf.natAbs * gs.foldl (groupBound useMarked targetM kHi) 0
  ((tot', shf'), (lt', ls'))
def initK (sh targetM kLo kHi : Nat) : StK :=
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let numBases := if useMarked then 5 else 1
  ((List.replicate numBases (List.replicate (kHi + 1 - kLo) 0),
    List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)), (0, 0))
/-- Balanced base-`2^B` digits of `v` from key `k`, for at most `fuel` keys; nonzero digits only. -/
def decodeK (B : Nat) : Nat → Nat → Int → PolyAB
  | 0, _, _ => []
  | fuel + 1, k, v =>
      let X : Int := Int.ofNat (2 ^ B)
      let r := v % X
      let d := if X ≤ 2 * r then r - X else r
      let v' := (v - d) / X
      if d == 0 then decodeK B fuel (k + 1) v' else (k, d) :: decodeK B fuel (k + 1) v'
/-! Storage form of a packed state: decoded lists (nonzero coefficients only) and the two bounds.
Used only to keep literal intermediate states small: `encS` re-encodes them, and every use is an
equality of packed states checked by the kernel. -/
abbrev StoreK := (List (List PolyAB) × List (List PolyAB)) × (Nat × Nat)
/-- `Σ c · 2^(B·κ)` over the list. -/
def evK (B : Nat) (p : PolyAB) : Int :=
  p.foldr (fun kv a => a + kv.2 * Int.ofNat (2 ^ (B * kv.1))) 0
def encS (Bt Bs : Nat) (L : StoreK) : StK :=
  ((L.1.1.map fun tw => tw.map (evK Bt), L.1.2.map fun tw => tw.map (evK Bs)), L.2)
def decS (Bt Bs F : Nat) (s : StK) : StoreK :=
  ((s.1.1.map fun tw => tw.map (decodeK Bt F 0), s.1.2.map fun tw => tw.map (decodeK Bs F 0)), s.2)

end Uniform2754.ChainDetailed.Product.RankCert
