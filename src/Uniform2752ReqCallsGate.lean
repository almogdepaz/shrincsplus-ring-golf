import Uniform2754CallsGate
import Uniform2754CallsOffers
import Alias29RootMiss

/-! Copy of `Uniform2754CallsGate` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/

/-! A fresh owner visit on independent 256-bit answers. Retain the exact
refusal ratio up to the last inequality. The carry and allowed ranks may
be chosen from the preceding history, before sampling the fresh tape. -/
open Uniform2754 Uniform2754.Calls

namespace Uniform2752Req.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd bal_rsd share_merkle)
open Alias29.SearchCost Alt131
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- A request gate with `n` accepted ranks. The 2,754 request is `Request = RequestOf (NS 0)`;
the structural parts of the owner visit hold for any `n`. -/
structure RequestOf (n : ℕ) where
  t : ℕ
  s : Finset ℕ
  carry : t < CT 0
  range : ∀ n ∈ s, n < NX 0
  count : s.card = n

def RequestOf.good {n : ℕ} (r : RequestOf n) := gate 0 r.t r.s
def RequestOf.anyOffer {n : ℕ} (r : RequestOf n) := offer 4 r.t

end
end Uniform2752Req.Calls
