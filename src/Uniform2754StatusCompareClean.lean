import HT3LaunchFirstHeader2752
import Uniform2754StatusCleanGroup
import Uniform2754StatusCloser
/-!
# Status §2.3, per-hash route: Loaded to the frame-64 decision is clean, with no input

`Loaded.first_header` closes `FirstHeader`, so `compare64_clean_full` holds unconditionally.

NAMED INPUT `AfterCompare sk h`: past the frame-64 decision the keygen run is clean (some run
from the loaded state with the decision's count ends at a state with `CleanAfter`).
`middle_of_after`: `AfterCompare` gives `CleanMiddle`. Composed with `valid_ext_clean` this leaves
`ke` and `∀ k h, AfterCompare (skAt k) h`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
namespace Alias29.U2752.HT3.Launch.StatusClean
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean CleanAfter)
open Uniform2754.StatusPath.Mark (Off)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem compare64_clean_full (root : Loaded m h seed ra sp s) :
    ∃ t u v x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧
      Runs m h s v (603+k) (1485+k) 6 ∧ Runs m h v z 664 1693 7 ∧
      Group.Decision64 m h s t u v x z ∧ CleanRuns m.image h Off s z (1267+k) :=
  Group.Loaded.compare64_clean root root.first_header

/-- NAMED INPUT. Past the frame-64 decision the keygen run is clean. -/
def AfterCompare (sk : SecretKey) (h : Hash) : Prop :=
  ∀ s, Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
      (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) s →
    ∃ z k, Runs .keygen h s z (1267+k) (3178+k) 13 ∧ CleanAfter Keygen.Image2752.image h Off z

theorem middle_of_after (sk : SecretKey) (h : Hash) (ha : AfterCompare sk h) :
    CleanMiddle sk h := by
  intro s ld
  obtain ⟨z,k,run,ca⟩ := ha s ld
  obtain ⟨_,_,_,_,z',k',run',_,_,_,_,c'⟩ := compare64_clean_full ld
  exact ⟨z,1267+k,3178+k,13,run,Group.clean_reach (a := 1267) (c := 3178) c' run' run,ca⟩

#print axioms compare64_clean_full
#print axioms middle_of_after
end Alias29.U2752.HT3.Launch.StatusClean
