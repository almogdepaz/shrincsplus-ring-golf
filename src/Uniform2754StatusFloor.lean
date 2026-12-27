import Uniform2754StatusOverlay
import Uniform2752FloorBridge
/-!
# Status §5.2: the `floor` field from the key evidence

Issue log §3's call floor for key generation: `floor_field` gives the `floor` input of
`valid_of_fields` from `KeyEvidence` via `Uniform2752.FloorBridge.mfloor_of_key`, given that the
network's key program has the call count of `machinePrograms s .keygen` (`hsame`).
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

variable {K ι : Type} (Q : ℕ) (S : K → Finset Table) (D : K → ι → Dispatch Q)
    (sk : K → ι → Starts → DigTab → SecretKey)
    (base : K → ι → Starts → DigTab → Hash)
    (All : K → ι → Starts → DigTab → Table → Prop)

/-- `floor` of `valid_of_fields` (Issue log §3), from the key evidence: the key run makes at
least three calls at every oracle (`FloorBridge.mfloor_of_key`). `hsame` says the network's
key program counts calls as the submission's machine key program does. -/
theorem floor_field {s : Submission} {A : Type} (ke : _root_.Alias29.U2752.KeyEvidence s A)
    (hsame : ∀ k i U (x : SecretKey) (h : Hash),
      calls h (((D k i).applyAt U).c.pg .keygen x) = calls h (machinePrograms s .keygen x)) :
    ∀ k i r H U, (D k i).wins (sk k i r H) (oracleAt base k i r H) U ∧ keepAt S All k i r H U →
      3 ≤ calls (oracleAt base k i r H U) (((D k i).applyAt U).c.pg .keygen (sk k i r H)) := by
  intro k i r H U _
  rw [hsame]
  exact Uniform2752.FloorBridge.mfloor_of_key ke _ _

#print axioms floor_field

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
