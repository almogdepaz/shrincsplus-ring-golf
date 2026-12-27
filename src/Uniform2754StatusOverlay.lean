import Uniform2754StatusKeyed
/-!
# Status §2.2 and §5.2: the oracle is U on L, and `consistent`

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`.

* `overlay base U`: the oracle `Hₑ(U,r,Y)` of §2.2, U on every one-block local cell and a
  base oracle elsewhere.
* `overlay_consistent`: the `consistent` field of `Network.Valid` (§5.2), for every layout.
* `valid_of_fields`: `ValidInput` from `pk` (§2.3) and `floor`/`low` (Issue log §3).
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

/-! ## §2.2: the oracle uses U on L -/

/-- `Hₑ(U,·)`: U on every one-block local cell, the base oracle elsewhere (§2.2). The base
carries `2^92 aₘ + rₘ` on A, Y on M and the installed exterior on the rest of D. -/
def overlay (base : Hash) (U : Table) : Hash := fun q =>
  if h : addr q < 2^512 then
    (if LocalKey (⟨addr q, h⟩ : Cell) then BitVec.ofFin (U ⟨addr q, h⟩) else base q)
  else base q

/-- §5.2 Consistency: for any layout, a selected query at a cell reads that cell of U. -/
theorem overlay_consistent {K' : Type} (w : Layout K') (base : Hash) (U : Table) (q : Query)
    (hq : selectedRegion w q) (k : Cell) (he : addr q = k.val) :
    overlay base U q = BitVec.ofFin (U k) := by
  obtain ⟨o, _, b, v, r, hp, _⟩ := hq
  have hloc : LocalKey k := local_packet (he.symm.trans hp)
  rcases k with ⟨kv, kp⟩
  dsimp only at he hloc ⊢
  subst he
  unfold overlay
  rw [dif_pos kp, if_pos hloc]

/-! ## §5.2: `ValidInput` from its fields -/

variable {K ι : Type} (Q : ℕ) (S : K → Finset Table) (D : K → ι → Dispatch Q)
    (sk : K → ι → Starts → DigTab → SecretKey)
    (base : K → ι → Starts → DigTab → Hash)
    (All : K → ι → Starts → DigTab → Table → Prop)

/-- The oracle of §5.2 at k,i,r,h: `Hₑ(U,r,Y(i,h))`. -/
def oracleAt (k : K) (i : ι) (r : Starts) (H : DigTab) (U : Table) : Hash := overlay (base k i r H) U

/-- §5.2: `valid` with `consistent` proved; `pk` (§2.3 with Signer visit §§1–2) and
`floor`/`low` (Issue log §3) on kept winning tables are the inputs. -/
theorem valid_of_fields
    (pk : ∀ k i r H U, (D k i).wins (sk k i r H) (oracleAt base k i r H) U ∧ keepAt S All k i r H U →
      evalWithAnswerFn (oracleAt base k i r H U) (((D k i).applyAt U).c.pg .keygen (sk k i r H)) =
        some ((D k i).applyAt U).c.pk)
    (floor : ∀ k i r H U, (D k i).wins (sk k i r H) (oracleAt base k i r H) U ∧ keepAt S All k i r H U →
      3 ≤ calls (oracleAt base k i r H U) (((D k i).applyAt U).c.pg .keygen (sk k i r H)))
    (low : ∀ k i r H U, (D k i).wins (sk k i r H) (oracleAt base k i r H) U ∧ keepAt S All k i r H U →
      ∀ m, 1 ≤ calls (oracleAt base k i r H U) (((D k i).applyAt U).c.pg .sign (sk k i r H, m))) :
    ValidInput Q S D sk (oracleAt base) All := by
  intro k i r H U hw
  exact ⟨fun _ p _ q hq c he => overlay_consistent _ (base k i r H) U q hq c he,
    pk k i r H U hw, floor k i r H U hw, low k i r H U hw⟩

#print axioms overlay_consistent
#print axioms valid_of_fields

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
