import Uniform2754StatusOverlay
import Uniform2752FloorBridge
import HonestCompressionBlocks
import ExecutionChargeAlgebra
import HT3LaunchSigner2752
import Images2752
/-!
# Status §5.2: the `low` field for the actual signer

Issue log §3: every sign run of `images2752` makes at least one call, at every oracle and
input. `HT3.Launch.loaded_signer` charges 380724 compressions before the first parent seek;
compressions are calls plus extra blocks, and no calls means no extra blocks. `low_field` gives
the `low` input of `valid_of_fields`, given that the network's sign program has the call count
of `machinePrograms _root_.Alias29.U2752.images2752 .sign` (`hsame`).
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

/-- No calls means no extra blocks. -/
theorem extra_zero {α : Type} (h : Hash) (p : OracleComp HashSpec α)
    (hc : _root_.Alias29.Contest.calls h p = 0) : _root_.Alias29.Contest.extraBlocks h p = 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k _ =>
    change 1 + _root_.Alias29.Contest.calls h (k (h q)) = 0 at hc
    omega

/-- The actual signer makes at least one call on every input and oracle: its run through the
leaf builder (`HT3.Launch.loaded_signer`) is charged 380724 compressions. -/
theorem sign_calls (sk : SecretKey) (msg : Message) (h : Hash) :
    1 ≤ _root_.Alias29.Contest.calls h (_root_.Alias29.U2752.images2752.run .sign (sk, msg)) := by
  obtain ⟨t, i, j, r, hi, _, _⟩ := _root_.Alias29.U2752.HT3.Launch.loaded_signer sk msg h
  have lim : 31226469 ≤ CYCLE_LIMIT := by first | decide | (unfold CYCLE_LIMIT; omega) | norm_num [CYCLE_LIMIT]
  have e := r (CYCLE_LIMIT - i)
  rw [show CYCLE_LIMIT - i + i = CYCLE_LIMIT by omega] at e
  have hc := congrArg ShrincsGolf.Riscv.Execution.compressions e
  rw [ShrincsGolf.Riscv.Execution.charge_compressions] at hc
  have total := ShrincsGolf.Submission.run_compressions_eq_calls_add _root_.Alias29.U2752.images2752 h .sign (sk, msg)
  rw [ShrincsGolf.Submission.run_compressions] at total
  have total := hc.symm.trans total
  by_contra hz
  have z : _root_.Alias29.Contest.calls h (_root_.Alias29.U2752.images2752.run .sign (sk, msg)) = 0 := by omega
  rw [z, extra_zero h _ z] at total
  omega

theorem machine_sign_calls (sk : SecretKey) (msg : Message) (h : Hash) :
    1 ≤ _root_.Alias29.Contest.calls h (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .sign (sk, msg)) := by
  show 1 ≤ _root_.Alias29.Contest.calls h ((·.output) <$> _root_.Alias29.U2752.images2752.run .sign (sk, msg))
  rw [_root_.Alias29.Contest.calls_map]
  exact sign_calls sk msg h

variable {K ι : Type} (Q : ℕ) (S : K → Finset Table) (D : K → ι → Dispatch Q)
    (sk : K → ι → Starts → DigTab → SecretKey)
    (base : K → ι → Starts → DigTab → Hash)
    (All : K → ι → Starts → DigTab → Table → Prop)

/-- `low` of `valid_of_fields` (Issue log §3) for the actual submission `images2752`: `hsame`
says the network's sign program counts calls as `machinePrograms _root_.Alias29.U2752.images2752 .sign` does. -/
theorem low_field
    (hsame : ∀ k i U (x : SecretKey × Message) (h : Hash),
      calls h (((D k i).applyAt U).c.pg .sign x) =
        calls h (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .sign x)) :
    ∀ k i r H U, (D k i).wins (sk k i r H) (oracleAt base k i r H) U ∧ keepAt S All k i r H U →
      ∀ m, 1 ≤ calls (oracleAt base k i r H U) (((D k i).applyAt U).c.pg .sign (sk k i r H, m)) := by
  intro k i r H U _ m
  rw [hsame]
  exact machine_sign_calls _ m _

#print axioms extra_zero
#print axioms sign_calls
#print axioms machine_sign_calls
#print axioms low_field

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
