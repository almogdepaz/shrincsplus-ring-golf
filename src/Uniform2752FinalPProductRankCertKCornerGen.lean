import Uniform2752FinalPProductRankCertCore

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Computable definitions only, no theorems: a copy of the corner
generation of `Uniform2752FinalPProductRankCertDefs` (`cornersAt` and its cumulative-count and
hat-bank helpers), in namespace `...RankCert.Gen`, with local copies of `Alias29.bin` and `NatBank`.
It only produces the literal corner pieces of the light corner-data modules by `eval%`; nothing is
assumed about it. Each piece is checked against the original `cornersAt` by the kernel in the
corner modules (`cornersAtK_sh_x`), so this module can import only the light core.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert.Gen

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-- Copy of `Short2755.Primary.RootGame.Alias29.bin`. -/
def bin (r f i : Nat) : Nat :=
  if i=0 then 2*f*2048 - r*2048
  else min (2*f*2048 - r*2048/2^i) (r*4096/2^i - f*2048)

/-- Copy of the `NatBank` of the cell modules. -/
inductive NatBank where
  | zero : Nat → NatBank
  | bit : NatBank → NatBank → NatBank

def NatBank.get : NatBank → Nat → Nat
  | .zero x, _ => x
  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)

def NatBank.build (f : Nat → Nat) : Nat → Nat → Nat → NatBank
  | 0, base, _ => .zero (f base)
  | d + 1, base, stride =>
      .bit (NatBank.build f d base (2 * stride)) (NatBank.build f d (base + stride) (2 * stride))

/-- Peel `n` 16-bit words from `val` in `O(n)` shifts. -/
def peelWords : Nat → Nat → List Nat
  | _, 0 => []
  | val, n + 1 => (val &&& 0xffff) :: peelWords (val >>> 16) n

/-! ### 4D Strict Cumulative Word-Count Tree (`Option`/`List`, Pure Structural Recursion) -/

def addOpt {α : Type} (add : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some x, some y => some (add x y)

def scanCum {α : Type} (add : α → α → α) (acc : Option α) :
    List (Option α) → List (Option α)
  | [] => [acc]
  | x :: xs => acc :: scanCum add (addOpt add acc x) xs

def buildCumStep {α : Type} (cap shift : Nat)
    (buildSub : List Nat → Option α) (addSub : α → α → α)
    (ws : List Nat) : Option (List (Option α)) :=
  if ws.isEmpty then none
  else
    let subs := (List.range (cap + 1)).map fun v =>
      buildSub (ws.filter fun w => ((w >>> shift) &&& 15) == v)
    some (scanCum addSub none subs)

def getCumStep {α : Type} (getSub : Option α → Nat)
    (t : Option (List (Option α))) (x : Nat) : Nat :=
  match t with
  | none => 0
  | some rows => getSub (rows.getD x none)

abbrev Cum1 := List (Option Nat)
abbrev Cum2 := List (Option Cum1)
abbrev Cum3 := List (Option Cum2)
abbrev Cum4 := Option (List (Option Cum3))

def buildCum0 (ws : List Nat) : Option Nat :=
  if ws.isEmpty then none else some ws.length

def addCum1 : Cum1 → Cum1 → Cum1 := addList (addOpt (· + ·))
def addCum2 : Cum2 → Cum2 → Cum2 := addList (addOpt addCum1)
def addCum3 : Cum3 → Cum3 → Cum3 := addList (addOpt addCum2)

def buildCumL3 (cap : Nat) : List Nat → Option Cum1 :=
  buildCumStep cap 12 buildCum0 (· + ·)

def buildCumL2 (cap : Nat) : List Nat → Option Cum2 :=
  buildCumStep cap 8 (buildCumL3 cap) addCum1

def buildCumL1 (cap : Nat) : List Nat → Option Cum3 :=
  buildCumStep cap 4 (buildCumL2 cap) addCum2

def buildCum4 (cap : Nat) : List Nat → Cum4 :=
  buildCumStep cap 0 (buildCumL1 cap) addCum3

def getCum0 : Option Nat → Nat
  | none => 0
  | some n => n

def getCum4 (ct : Cum4) (x0 x1 x2 x3 : Nat) : Nat :=
  getCumStep
    (fun t1 => getCumStep
      (fun t2 => getCumStep
        (fun t3 => getCumStep getCum0 t3 x3) t2 x2) t1 x1) ct x0

/-! ### Base-`2^224` Dyadic Hat Bank and 4 Separated 1D Forward Differences -/

def hatPackedNat (N f : Nat) : Nat :=
  (List.range 12).foldl
    (fun acc b => acc + bin N f b * (uBaseNat ^ b)) 0

def buildHatBank (N : Nat) : NatBank :=
  NatBank.build (fun f => if f ≤ N then hatPackedNat N f else 0) 11 0 1

def diff1D {α : Type} (sub : α → α → α) (zero : α) : List α → List α
  | [] => []
  | x :: rest =>
      match rest with
      | [] => [sub x zero]
      | y :: _ => sub x y :: diff1D sub zero rest

def subPair (p q : Int × Int) : Int × Int := (p.1 - q.1, p.2 - q.2)
def subList1 : List (Int × Int) → List (Int × Int) → List (Int × Int) := addList subPair
def subList2 : List (List (Int × Int)) → List (List (Int × Int)) → List (List (Int × Int)) :=
  addList subList1
def subList3 :
    List (List (List (Int × Int))) → List (List (List (Int × Int))) → List (List (List (Int × Int))) :=
  addList subList2

def buildCorners (sh : Nat) : List Corner :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let T := cap + 1
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  let g0 : List (List (List (List (Int × Int)))) :=
    (List.range L).map fun x0 =>
      (List.range L).map fun x1 =>
        (List.range L).map fun x2 =>
          (List.range L).map fun x3 =>
            let f := getCum4 ct x0 x1 x2 x3
            (((2048 * f : Nat) : Int), ((hBank.get f : Nat) : Int))
  let z1 : List (Int × Int) := List.replicate L (0, 0)
  let z2 : List (List (Int × Int)) := List.replicate L z1
  let z3 : List (List (List (Int × Int))) := List.replicate L z2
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
def g0Row (sh x0 : Nat) : List (List (List (Int × Int))) :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  (List.range L).map fun x1 =>
    (List.range L).map fun x2 =>
      (List.range L).map fun x3 =>
        let f := getCum4 ct x0 x1 x2 x3
        (((2048 * f : Nat) : Int), ((hBank.get f : Nat) : Int))

/-- The three inner forward differences of one grid row, in the order of `buildCorners`. -/
def rowDiff3 (sh : Nat) (p3 : List (List (List (Int × Int)))) : List (List (List (Int × Int))) :=
  let L := shapeCap sh + 2
  let z1 : List (Int × Int) := List.replicate L (0, 0)
  let z2 : List (List (Int × Int)) := List.replicate L z1
  diff1D subList2 z2 ((p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1).map
    fun p2 => diff1D subList1 z1 p2)

/-- The `x0` cube of the 4D difference grid of `buildCorners`, from rows `x0` and `x0 + 1`. -/
def cubeAt (sh x0 : Nat) : List (List (List (Int × Int))) :=
  let L := shapeCap sh + 2
  let z3 : List (List (List (Int × Int))) :=
    List.replicate L (List.replicate L (List.replicate L (0, 0)))
  subList3 (rowDiff3 sh (g0Row sh x0)) (if x0 + 1 < L then rowDiff3 sh (g0Row sh (x0 + 1)) else z3)

/-- The nonzero corners of one cube, as in the body of `buildCorners`. -/
def cornersOfCube (sh x0 : Nat) (cube : List (List (List (Int × Int)))) : List Corner :=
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
def cornersAt (sh x0 : Nat) : List Corner := cornersOfCube sh x0 (cubeAt sh x0)

/-- The corner list as the concatenation of its `x0` slices. -/
def buildCornersC (sh : Nat) : List Corner :=
  (List.range (shapeCap sh + 2)).flatMap (cornersAt sh)

end Uniform2754.ChainDetailed.Product.RankCert.Gen
