import Uniform2752FinalPProductRankCertCore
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

/-- The packed corner fold. -/
def accumCornersK (Bt Bs sh targetM kLo kHi : ℕ) : StK :=
  (buildCornersC sh).foldl
    (stepK (Int.ofNat (2 ^ Bt)) (Int.ofNat (2 ^ (16 * Bt))) (Int.ofNat (2 ^ Bs))
      (Int.ofNat (2 ^ (16 * Bs))) sh targetM kLo kHi) (initK sh targetM kLo kHi)

/-- The packed slice certificate. -/
def checkShapeSliceK (Bt Bs sh targetM kLo kHi : ℕ) : Bool :=
  checkFromStK Bt Bs sh targetM kLo kHi (accumCornersK Bt Bs sh targetM kLo kHi)

end Uniform2754.ChainDetailed.Product.RankCert
