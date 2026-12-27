import HT3LaunchRouteLoaded2752
import Uniform2754StatusCompareClean
/-!
# Status §2.3, per-hash route: both frame-64 continuations are clean

Clean twins of `HT3LaunchRoute2752` and `HT3LaunchRouteLoaded2752`:

* `clean_drop`: a clean run stays clean after an ordinary prefix is dropped.
* `Route.clean`: the continuation `Route … z y i j n` after the frame-64 comparison is clean for
  `i` steps. On the miss branch (`n = 0`) it makes no HASH (`zero_clean`). On the match branch
  (`n = 1`) its one HASH is the parent insertion at frame 64, whose header word is a live frame
  header (`live_header`, low twelve bits 512 or 256). The insertion is clean by
  `ReturningRight.insert_clean`, and the remaining 93 steps make no HASH.
* `Loaded.route64_clean`: from the loaded state through either branch, `CleanRuns s y (1267+k+i)`,
  with no named input (FirstHeader is discharged by `first_header`).
-/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean retarget pathAll_map)
open Uniform2754.StatusPath.Mark (Off)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i j n : Nat}

theorem clean_drop {im : Image} {P : Query → Prop} {a b : Nat}
    (hc : Clean im h P x (b + a)) (st : Steps im x a a z) : Clean im h P z b := by
  have p := hc.path
  rw [st.execute b, pathAll_map] at p
  exact ⟨p⟩

theorem Route.clean (a : Route m h s v x z y i j n) (r : Loaded m h seed ra sp s) :
    CleanRuns m.image h Off z y i := by
  rcases a.outcome with ⟨_,rfl,rfl,rfl,_⟩ | ⟨same,rfl,rfl,rfl,_⟩
  · exact zero_clean a.run Off
  obtain ⟨_,_,_,_,_,_,d⟩ := a.history
  have b := d.before.group
  have pa := d.before.pending
  have inputs : EmptyParent x (addr 64) (addr 32) 0x321030 16 :=
    table (j := 64) b.live r b.link (by unfold emptyAt slotOK untouched Fits; decide +kernel)
  have draw : ReturningRight m x (addr 64) 0x3c3030 0x3c5790 := by
    refine ⟨b.pc,b.mode,b.parent,pa.step,?_,?_,same,?_,?_,?_,?_,?_⟩
    · rw [b.frame]; exact pa.start
    · rw [b.frame]; exact b.start
    · rw [b.frame]; unfold Span; decide
    · rw [b.frame]; unfold Span; decide
    all_goals unfold Span; decide
  have hdr := live_header b.live r b.link (j := 64) (by decide) (by decide)
    (by unfold untouched; decide +kernel)
  obtain ⟨_,f,ins,_,c⟩ := draw.insert_clean inputs (by constructor <;> decide)
    (by constructor <;> decide) h hdr
  have zf : Runs m h z f 47 194 1 :=
    runs_sub (k := 47) (d := 194) (e := 1) (LeafAll.steps d.steps)
      (runs_cast ins (by omega) (by omega) (by omega))
  have cz : CleanRuns m.image h Off z f 47 := retarget (clean_drop (a := 25) c.clean d.steps) zf
  have rest : Runs m h f y 93 93 0 :=
    runs_sub (k := 93) (d := 93) (e := 0) zf (runs_cast a.run (by omega) (by omega) (by omega))
  exact cz.trans (zero_clean rest Off)

end Alias29.U2752.HT3.Launch.Group

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean retarget)
open Uniform2754.StatusPath.Mark (Off)
open Alias29.U2752.HT3.Launch.Group (Route)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Loaded.route64_clean (r : Loaded m h seed ra sp s) :
    ∃ v x z y k i j n, Runs m h s y (1267+k+i) (3178+k+j) (13+n) ∧ k ≤ 30 ∧
      Runs m h s z (1267+k) (3178+k) 13 ∧ Route m h s v x z y i j n ∧
      CleanRuns m.image h Off s y (1267+k+i) := by
  obtain ⟨v,x,z,y,k,i,j,n,run,le,prior,out⟩ := r.route64
  refine ⟨v,x,z,y,k,i,j,n,run,le,prior,out,?_⟩
  obtain ⟨_,_,_,_,z',k',run',_,_,_,_,c'⟩ := Group.Loaded.compare64_clean r r.first_header
  have c1 : CleanRuns m.image h Off s z (1267+k) :=
    retarget (Group.clean_reach (a := 1267) (c := 3178) c' run' prior) prior
  exact c1.trans (out.clean r)

#print axioms Group.clean_drop
#print axioms Group.Route.clean
#print axioms Loaded.route64_clean
end Alias29.U2752.HT3.Launch
