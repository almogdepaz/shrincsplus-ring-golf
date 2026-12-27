import Uniform2754StatusKeyed
/-!
# Status §3.2: the seen equality

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`, §3.2 (lines 300–310). With
`Zₖ = Dispatch.fixed Q Nₖ`: `v.seen budget U = Bₑ(U)` (`seen_eq`), `x.status Rₑ U = Bₑ(U)`
(`status_fixed`, and `status_plugged` for the adapter `v = Fresh.adapter Nₖ i`), and the class
of `comparison_of_plugged` is S(e,b) = {U ∈ Aₑ | Bₑ(U) = b} (`chunk_fixed`, `classAt_fixed`).
Bₑ is `successVec`, built from the four fields `m, key, policy, fuel` of `ss p`.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)

namespace Outer
namespace Joint
namespace Services
namespace StatusClasses

/-- Bₑ(U) of Status §3.1 for a network: the success bit at every place, from the four chosen
fields of `ss p`. -/
def successVec (N : Network) (U : Table) : Mask := fun p =>
  ∃ out, Success (N.ss p).m p (N.ss p).key (N.ss p).policy U (N.ss p).fuel out

/-- Status §3.2: `seen` depends only on the four fields, so it is Bₑ at every budget. -/
theorem seen_eq (N : Network) (q : ℕ) (U : Table) : N.seen q U = successVec N U := by
  funext p
  apply propext
  simp only [Network.seen, actualMask, bits, Config.good, core, successes, Network.start,
    Network.specs, Network.rows, Network.runtime, mem_filter, mem_univ, true_and, successVec]

/-- `x.status Rₑ U = Bₑ(U)` for `x = Dispatch.fixed Q N`. -/
theorem status_fixed (Q : ℕ) (N : Network) (R U : Table) :
    (Dispatch.fixed Q N).status R U = successVec N U := by
  unfold Dispatch.status Dispatch.fixed
  exact seen_eq N Q U

/-- The same for the adapter at any fibre table i (`v = Fresh.adapter N i`). -/
theorem status_plugged (Q : ℕ) (N : Network) (i : FibTab) (R U : Table) :
    (Strong2754.Fresh.plugged (Dispatch.fixed Q N) i).status R U = successVec N U := by
  rw [plugged_status]
  exact status_fixed Q N R U

/-- The class of the chunk at `Dispatch.fixed Q N` is S(e,b) of §3.1: the tables in the
surroundings of R with success vector b. -/
theorem chunk_fixed (Q : ℕ) (N : Network) (R : Table) (b : Mask) :
    chunk (Dispatch.fixed Q N).status R b = (surroundings R).filter (fun U => successVec N U = b) := by
  ext U
  simp only [chunk, sliceGood, mem_filter, status_fixed]

/-- With `Zₖ = Dispatch.fixed Q Nₖ`, the plugged class `classAt` of `comparison_of_plugged` is
S(e,b), for every fibre table. -/
theorem classAt_fixed {K : Type} (Q : ℕ) (N : K → Network) (R : K → Table) (b : K → Mask) (k : K) :
    classAt Q (fun k => Dispatch.fixed Q (N k)) R b k =
      (surroundings (R k)).filter (fun U => successVec (N k) U = b k) :=
  chunk_fixed Q (N k) (R k) (b k)

#print axioms seen_eq
#print axioms status_fixed
#print axioms status_plugged
#print axioms chunk_fixed
#print axioms classAt_fixed

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
