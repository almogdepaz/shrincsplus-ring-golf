import Uniform2754StatusTie
import Uniform2754StatusCloser
/-!
# Status §2.3, §5.2: `valid` from the clean keygen run

`valid_machine` is `valid_wired` with the machine-level avoidance `hav` (the keygen program of
`images2752` avoids L, A and M) in place of `hplan` and `htree`. `keygen_avoids` of
`Uniform2754StatusCloser` gives `hav` from `CleanMiddle`, so `valid_ext_clean` is `valid_ext` with
`∀ k h, CleanMiddle (skAt k) h` in place of `hplan` and `htree`. The remaining inputs are `ke`
and that one.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`.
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
open _root_.Alias29.U2752 (KeyEvidence images2752)

section
variable {K : Type} (Q : ℕ) (S : K → Finset Table) (N : K → Network) (skAt : K → SecretKey)
    (ext : K → Hash) (val : K → FibTab → Starts → DigTab → Hash)
    (All : K → FibTab → Starts → DigTab → Table → Prop)
variable (hsz : ∀ k, (N k).sz = images2752.sizes)
    (hpg : ∀ k, HEq (N k).c.pg (_root_.Alias29.Contest.machinePrograms images2752))
include hsz hpg

/-- `valid_wired` with the keygen program's avoidance in place of `hplan` and `htree`. -/
theorem valid_machine (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (hav : ∀ k, Avoids (fun q => IsLocal q ∨ SeedOrMsg q)
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen (skAt k)))
    (hpk : ∀ k, evalWithAnswerFn (ext k) (_root_.Alias29.Contest.machinePrograms images2752 .keygen (skAt k)) =
      some (N k).c.pk) :
    ValidInput Q S (plugAt Q (fun k => Dispatch.fixed Q (N k))) (fun k _ _ _ => skAt k)
      (oracleAt (baseAt ext (fun _ => SeedOrMsg) val)) All := by
  refine valid_of_fields (Q := Q) (S := S) (D := plugAt Q (fun k => Dispatch.fixed Q (N k)))
    (sk := fun k _ _ _ => skAt k) (base := baseAt ext (fun _ => SeedOrMsg) val) (All := All)
    ?_ ?_ ?_
  · refine pk_field (Q := Q) (S := S) (D := plugAt Q (fun k => Dispatch.fixed Q (N k)))
      (skAt := skAt) (ext := ext) (V := fun _ => SeedOrMsg) (val := val) (All := All) ?_ ?_ ?_
    · intro k i U h₁ h₂ agree
      exact (keygen_eval Q N hsz hpg k i U _ h₁).trans
        ((hav k h₁ h₂ agree).trans (keygen_eval Q N hsz hpg k i U _ h₂).symm)
    · intro k i U _
      have hp : ((plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U).c.pk = (N k).c.pk := by
        rw [apply_wired]
        unfold Strong2754.Fresh.adapter
        exact sub_pk (N k) _
      rw [hp]
      exact (keygen_eval Q N hsz hpg k i U _ (ext k)).trans (hpk k)
    · intro k i r H U _
      have e := (keygen_eval Q N hsz hpg k i U (skAt k) (oracleAt (baseAt ext (fun _ => SeedOrMsg) val) k i r H U)).trans
        (key_some ke (skAt k) _)
      exact (congrArg Option.isSome e).trans rfl
  · exact floor_field Q S _ _ _ All ke (keygen_same Q N hsz hpg)
  · exact low_field Q S _ _ _ All (sign_same Q N hsz hpg)
end

/-- `valid_ext` from the clean keygen run: `CleanMiddle` at every key and oracle replaces `hplan`
and `htree`. -/
theorem valid_ext_clean {K : Type} (Q : ℕ) (S : K → Finset Table) (skAt : K → SecretKey)
    (All : K → FibTab → Starts → DigTab → Table → Prop)
    (D : Finset Query) (seedOf : K → BitVec 128)
    (cover : ∀ k a, _root_.Alias29.U2754.Images.request (seedOf k) a ∈ D)
    (raw : K → _root_.Alias29.U2754.Images.RawTable) (z : K → ↥D → BitVec 256)
    (a : K → Message → ℕ)
    (c : K → Common images2752.sizes) (ss : K → Place → Spec images2752.sizes)
    (fb : K → Feed images2752.sizes)
    (src : ∀ k, ∀ p, let s := ss k p
      Data → Cursor (Owner s.m) (Book s.m) → (Owner s.m × Coord → Finset Label) →
        Channel images2752.sizes (Owner s.m × Coord))
    (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (hm : ∀ k h, _root_.Alias29.U2752.HT3.Launch.StatusClean.CleanMiddle (skAt k) h) :
    ValidInput Q S (plugAt Q (fun k => Dispatch.fixed Q
        (wiredNet (c k) (ss k) (fb k) (src k) (keyAt ke skAt (extAt D seedOf cover raw z) k))))
      (fun k _ _ _ => skAt k)
      (oracleAt (baseAt (extAt D seedOf cover raw z) (fun _ => SeedOrMsg)
        (valAt skAt (extAt D seedOf cover raw z) a))) All :=
  valid_machine (Q := Q) (S := S)
    (N := fun k => wiredNet (c k) (ss k) (fb k) (src k) (keyAt ke skAt (extAt D seedOf cover raw z) k))
    (skAt := skAt) (ext := extAt D seedOf cover raw z)
    (val := valAt skAt (extAt D seedOf cover raw z) a) (All := All)
    (fun _ => rfl) (fun _ => HEq.rfl) ke
    (fun k => _root_.Alias29.U2752.HT3.Launch.StatusClean.keygen_avoids (skAt k) (hm k))
    (fun k => keyAt_eq ke skAt (extAt D seedOf cover raw z) k)

#print axioms valid_machine
#print axioms valid_ext_clean

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
