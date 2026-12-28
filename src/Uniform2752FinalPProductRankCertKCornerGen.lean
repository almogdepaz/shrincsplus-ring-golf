import Uniform2752FinalPProductRankCertCore

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Computable definitions only, no theorems: a copy of the hat-bank part
of the corner generation of `Uniform2752FinalPProductRankCertDefs` (`hatPackedNat`, `buildHatBank`,
`g0Row`, `cubeAt`, `cornersAt`; the other helpers are shared from the core), in namespace `...RankCert.Gen`, with local copies of `Alias29.bin` and `NatBank`.
It only produces the literal corner pieces of the light corner-data modules by `eval%`; nothing is
assumed about it. `Uniform2752FinalPProductRankCertKCornerBridge` proves `Gen.cornersAt = cornersAt`.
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

/-! ### 4D Strict Cumulative Word-Count Tree (`Option`/`List`, Pure Structural Recursion) -/

/-! ### Base-`2^224` Dyadic Hat Bank and 4 Separated 1D Forward Differences -/

def hatPackedNat (N f : Nat) : Nat :=
  (List.range 12).foldl
    (fun acc b => acc + bin N f b * (uBaseNat ^ b)) 0

def buildHatBank (N : Nat) : NatBank :=
  NatBank.build (fun f => if f ≤ N then hatPackedNat N f else 0) 11 0 1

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

/-- The `x0` cube of the 4D difference grid of `buildCorners`, from rows `x0` and `x0 + 1`. -/
def cubeAt (sh x0 : Nat) : List (List (List (Int × Int))) :=
  let L := shapeCap sh + 2
  let z3 : List (List (List (Int × Int))) :=
    List.replicate L (List.replicate L (List.replicate L (0, 0)))
  subList3 (rowDiff3 sh (g0Row sh x0)) (if x0 + 1 < L then rowDiff3 sh (g0Row sh (x0 + 1)) else z3)

/-- The corners of `buildCorners sh` with first coordinate `x0`. -/
def cornersAt (sh x0 : Nat) : List Corner := cornersOfCube sh x0 (cubeAt sh x0)

end Uniform2754.ChainDetailed.Product.RankCert.Gen
