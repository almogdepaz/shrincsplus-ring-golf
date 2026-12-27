import Uniform2752FinalPProductRankCertDefs

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Computable definitions only, no theorems: the Kronecker-packed
form of the corner fold of `Uniform2752FinalPProductRankCertDefs`.
* A `PolyAB` with keys `16a + b` is packed as one integer, its value at `X = 2^B`. `mulTri p c10 c01 c00`
  becomes multiplication by `triK = c00 + c01·X + c10·X^16`.
* `stepK` folds one corner into the packed accumulators (total and send-shifted parts, with separate
  radices `2^Bt`, `2^Bs`). It groups the 8 masks of a corner by equal slot data and sums their signs
  (`maskGroups`). The send-shifted towers are packed before `filterActiveAB`, which is applied once
  after decoding. It also accumulates l1 bounds `lt`, `ls` on all coefficients.
* `checkFromStK` checks `2·lt < 2^Bt` and `2·ls < 2^Bs`, then runs the unchanged `checkFromAcc` on
  the decoded accumulator `finishK` (balanced base-`2^B` digits, `16·(targetM + kHi) + 1` of them).
* `checkShapeSliceK Bt Bs sh m kLo kHi` is the packed slice certificate.
* `StoreK`, `encS`, `decS`: a stored (decoded) form of packed states, so the literal intermediate states of
  a slice module stay small; `encS` re-encodes (`evK`).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1024

/-- Packed trinomial `c00 + c01·X + c10·X16` for `mulTri p c10 c01 c00`. -/
def triK (X X16 : ℤ) (c : ℤ × ℤ × ℤ) : ℤ :=
  Int.add (Int.add c.2.2 (Int.mul c.2.1 X)) (Int.mul c.1 X16)

def powTriK (t : ℤ) : ℕ → ℤ → ℤ
  | 0, p => p
  | n + 1, p => powTriK t n (Int.mul p t)

def buildBasesK (X X16 : ℤ) (useMarked : Bool) (targetM : ℕ) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : List ℤ :=
  if !useMarked then [powTriK (triK X X16 f) targetM 1]
  else
    let ent := powTriK (triK X X16 f) (targetM - 1) 1
    [Int.mul ent (triK X X16 f), Int.mul ent (triK X X16 sl.1), Int.mul ent (triK X X16 sl.2.1),
     Int.mul ent (triK X X16 sl.2.2.1), Int.mul ent (triK X X16 sl.2.2.2)]

def totTowerK (t cs : ℤ) (kLo : ℕ) : ℕ → ℕ → ℤ → List ℤ
  | 0, kCur, p => if kLo ≤ kCur then [Int.mul cs p] else []
  | rem + 1, kCur, p =>
      let rest := totTowerK t cs kLo rem (kCur + 1) (Int.mul p t)
      if kLo ≤ kCur then Int.mul cs p :: rest else rest

def shfTowerK (t sgn : ℤ) (kLo : ℕ) : ℕ → ℕ → ℤ → List ℤ
  | 0, kCur, p => if kLo ≤ kCur then [if kCur == 0 then 0 else Int.mul sgn p] else []
  | rem + 1, kCur, p =>
      let rest := shfTowerK t sgn kLo rem (kCur + 1) (Int.mul p t)
      if kLo ≤ kCur then (if kCur == 0 then 0 else Int.mul sgn p) :: rest else rest

def addTowerK : List ℤ → List ℤ → List ℤ := addList Int.add
def addBasisK : List (List ℤ) → List (List ℤ) → List (List ℤ) := addList addTowerK

abbrev SlotData := (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) ×
  ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))

/-- Add weight `w` to the group of `d`, or start a new group. -/
def addGroup (g : List (ℤ × SlotData)) (w : ℤ) (d : SlotData) : List (ℤ × SlotData) :=
  match g with
  | [] => [(w, d)]
  | (v, e) :: rest => if e = d then (v + w, e) :: rest else (v, e) :: addGroup rest w d

/-- The masks of a corner grouped by equal slot data, with summed signs. -/
def maskGroups (N st : ℕ) (pt : Corner) (masks : List ℕ) : List (ℤ × SlotData) :=
  masks.foldl (fun g mask => addGroup g (maskSign mask) (slotPolysCorner N st pt mask uBase)) []

/-- `|c10| + |c01| + |c00|`. -/
def normTri (c : ℤ × ℤ × ℤ) : ℕ := c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs

/-- An l1 bound for every basis polynomial of `buildBases useMarked targetM f sl`. -/
def baseBound (useMarked : Bool) (targetM : ℕ) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : ℕ :=
  if !useMarked then normTri f ^ targetM
  else normTri f ^ (targetM - 1) *
    max (normTri f) (max (normTri sl.1) (max (normTri sl.2.1)
      (max (normTri sl.2.2.1) (normTri sl.2.2.2))))

/-- `max 1 ‖c‖ ^ kHi`, a bound for `‖c‖ ^ k` with `k ≤ kHi`. -/
def towerFactor (c : ℤ × ℤ × ℤ) (kHi : ℕ) : ℕ := (max 1 (normTri c)) ^ kHi

/-- Packed state: (total, send-shifted) accumulators and their l1 bounds. -/
abbrev StK := (List (List ℤ) × List (List ℤ)) × (ℕ × ℕ)

def masksOf (sh targetM : ℕ) : List ℕ :=
  if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]

def useMarkedOf (sh targetM : ℕ) : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)

/-- Packed total-part towers of one corner, slot data `d` (mask 0, `zVal = 1`). -/
def towersTotK (X X16 : ℤ) (useMarked : Bool) (targetM kLo kHi : ℕ) (cs : ℤ) (d : SlotData) :
    List (List ℤ) :=
  (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
    totTowerK (triK X X16 d.1) cs kLo kHi 0 p0

/-- Packed send-shifted towers (unfiltered) of one mask group with summed sign `w`. -/
def towersShfK (X X16 : ℤ) (useMarked : Bool) (targetM kLo kHi : ℕ) (w : ℤ) (d : SlotData) :
    List (List ℤ) :=
  (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
    shfTowerK (triK X X16 d.1) w kLo kHi 0 p0

def groupStepK (X X16 : ℤ) (useMarked : Bool) (targetM kLo kHi : ℕ) (M : List (List ℤ))
    (wd : ℤ × SlotData) : List (List ℤ) :=
  if wd.1 == 0 then M else addBasisK M (towersShfK X X16 useMarked targetM kLo kHi wd.1 wd.2)

def groupBound (useMarked : Bool) (targetM kHi : ℕ) (a : ℕ) (wd : ℤ × SlotData) : ℕ :=
  if wd.1 == 0 then a
  else a + wd.1.natAbs * baseBound useMarked targetM wd.2.2.1 wd.2.2.2 * towerFactor wd.2.1 kHi

def stepK (Xt X16t Xs X16s : ℤ) (sh targetM kLo kHi : ℕ) (s : StK) (pt : Corner) : StK :=
  let N := shapeRadix sh
  let st := shapeStart sh
  let useMarked := useMarkedOf sh targetM
  let numBases := if useMarked then 5 else 1
  let initBases : List (List ℤ) := List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)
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

def initK (sh targetM kLo kHi : ℕ) : StK :=
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let numBases := if useMarked then 5 else 1
  ((List.replicate numBases (List.replicate (kHi + 1 - kLo) 0),
    List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)), (0, 0))

/-- Balanced base-`2^B` digits of `v` from key `k`, for at most `fuel` keys; nonzero digits only. -/
def decodeK (B : ℕ) : ℕ → ℕ → ℤ → PolyAB
  | 0, _, _ => []
  | fuel + 1, k, v =>
      let X : ℤ := Int.ofNat (2 ^ B)
      let r := v % X
      let d := if X ≤ 2 * r then r - X else r
      let v' := (v - d) / X
      if d == 0 then decodeK B fuel (k + 1) v' else (k, d) :: decodeK B fuel (k + 1) v'

/-- Decoded send-shifted tower, with `filterActiveAB` applied at `kCur = kLo + i`. -/
def shfFinish (Bs F targetM kLo : ℕ) : ℕ → List ℤ → List PolyAB
  | _, [] => []
  | i, v :: r =>
      (if kLo + i == 0 then [] else filterActiveAB (kLo + i + targetM) 1 (decodeK Bs F 0 v)) ::
        shfFinish Bs F targetM kLo (i + 1) r

/-- Decoded accumulator; `F = 16 * (targetM + kHi) + 1` digits bound every key. -/
def finishK (Bt Bs targetM kLo kHi : ℕ) (acc : List (List ℤ) × List (List ℤ)) :
    List (List PolyAB) × List (List PolyAB) :=
  (acc.1.map fun tw => tw.map (decodeK Bt (16 * (targetM + kHi) + 1) 0),
   acc.2.map (shfFinish Bs (16 * (targetM + kHi) + 1) targetM kLo 0))

def checkFromStK (Bt Bs sh targetM kLo kHi : ℕ) (s : StK) : Bool :=
  decide (2 * s.2.1 < 2 ^ Bt) && decide (2 * s.2.2 < 2 ^ Bs) &&
  checkFromAcc sh targetM kLo kHi (finishK Bt Bs targetM kLo kHi s.1)

/-! Storage form of a packed state: decoded lists (nonzero coefficients only) and the two bounds.
Used only to keep literal intermediate states small: `encS` re-encodes them, and every use is an
equality of packed states checked by the kernel. -/

abbrev StoreK := (List (List PolyAB) × List (List PolyAB)) × (ℕ × ℕ)

/-- `Σ c · 2^(B·κ)` over the list. -/
def evK (B : ℕ) (p : PolyAB) : ℤ :=
  p.foldr (fun kv a => a + kv.2 * Int.ofNat (2 ^ (B * kv.1))) 0

def encS (Bt Bs : ℕ) (L : StoreK) : StK :=
  ((L.1.1.map fun tw => tw.map (evK Bt), L.1.2.map fun tw => tw.map (evK Bs)), L.2)

def decS (Bt Bs F : ℕ) (s : StK) : StoreK :=
  ((s.1.1.map fun tw => tw.map (decodeK Bt F 0), s.1.2.map fun tw => tw.map (decodeK Bs F 0)), s.2)

/-- The packed corner fold. -/
def accumCornersK (Bt Bs sh targetM kLo kHi : ℕ) : StK :=
  (buildCornersC sh).foldl
    (stepK (Int.ofNat (2 ^ Bt)) (Int.ofNat (2 ^ (16 * Bt))) (Int.ofNat (2 ^ Bs))
      (Int.ofNat (2 ^ (16 * Bs))) sh targetM kLo kHi) (initK sh targetM kLo kHi)

/-- The packed slice certificate. -/
def checkShapeSliceK (Bt Bs sh targetM kLo kHi : ℕ) : Bool :=
  checkFromStK Bt Bs sh targetM kLo kHi (accumCornersK Bt Bs sh targetM kLo kHi)

end Uniform2754.ChainDetailed.Product.RankCert
