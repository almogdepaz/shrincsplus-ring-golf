import HT3LaunchFifthLoaded2752
import Uniform2754StatusCleanJoin
/-!
# Status §2.3, per-hash route: the loaded run to the fifth seek is clean

Clean twins, with the counts of main, of the segments from the first seek on frame 514 to the
seek on frame 516:

* `FreshTip.save_clean`, `ThirdSeek.entry_clean`, `FourthSeek.entry_clean`: the zero-nonce tip
  saves (6 + 62 steps). Their headers 0x23100 and 0x33100 have low twelve bits 256.
* `SecondPair.clean` (97 steps), `SecondInsertion.clean` (144 steps; header 0x13200, low twelve
  bits 512).
* `FourthSeek.clean`: from the loaded state to the fourth seek (312 + k steps).
* `Loaded.fifth_clean`: from the loaded state to the fifth seek (603 + k steps).

NAMED INPUT `ThirdClean m h s`: the run from the loaded state `s` to the first seek on frame 514
(the first insertion, its ascent and the descent to the third tip; 205 + i steps) is clean. Its
proof on main is existential in its pieces (`Loaded.first_insert_keep`).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean retarget pathAll_hQuery clean_of_sim)
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses.HT3Words (hash_outside)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

/-- A fresh zero-nonce tip save is clean when its header has low twelve bits 256. -/
theorem FreshTip.save_clean {node par buf head dest : Word}
    (tip : FreshTip m v node par buf head dest) (h : Hash) (hd : head.toNat % 4096 = 256) :
    Clean m.image h Off v 68 := by
  obtain ⟨t,steps,pc,ptr,kept,ready,room,modulus,_,_⟩ := tip.enter
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signer
  have sim := ready.saved code pc room (m := 1) (by unfold Fits; decide) modulus
  have ht : TopHash.header t = head := by
    unfold TopHash.header
    rw [ptr]
    refine (congrFun kept.mem _).trans ?_
    rw [← tip.frame]
    exact tip.header
  have hoff : Off (TopHash.packet (TopHash.tipWords t)) := hash_outside t _ (.inr rfl) (by rw [ht]; exact .inr (.inr (.inl hd)))
  obtain ⟨_,clean,_,_⟩ := clean_of_sim (h := h) (cost := ⟨62,209,1,1⟩)
    (Post := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a (TopHash.nonce t) 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) (pathAll_hQuery _ hoff)
  exact Uniform2754.StatusPath.Clean.steps steps clean.clean

theorem ThirdSeek.entry_clean (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    ∃ u, Runs m h v u 68 215 1 ∧ ThirdEntry m h s v u ∧ CleanRuns m.image h Off v u 68 := by
  obtain ⟨u,run,e⟩ := a.entry r
  refine ⟨u,run,e,retarget ?_ run⟩
  obtain ⟨t,steps,tip⟩ := a.tip r
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signer
  have sim := tip.ready.saved code tip.pc tip.space (m := 1) (by unfold Fits; decide) tip.modulus
  have hoff : Off (TopHash.packet (TopHash.tipWords t)) := hash_outside t _ (.inr rfl)
    (by rw [tip.header]; exact .inr (.inr (.inl (by decide))))
  obtain ⟨_,clean,_,_⟩ := clean_of_sim (h := h) (cost := ⟨62,209,1,1⟩)
    (Post := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a (TopHash.nonce t) 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) (pathAll_hQuery _ hoff)
  exact Uniform2754.StatusPath.Clean.steps steps clean.clean

theorem FourthSeek.entry_clean (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ u, Runs m h v u 68 215 1 ∧ FreshEntry m h v u (addr 515) 0x4bbf88 (fourthAnswer h s) ∧
      CleanRuns m.image h Off v u 68 := by
  obtain ⟨u,run,e⟩ := a.entry r
  exact ⟨u,run,e,retarget ((a.fresh r).save_clean h (by decide)) run⟩

theorem SecondPair.clean (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) : Clean m.image h Off v 97 := by
  obtain ⟨_,_,_,run,_,st1,_,st2,_,st3,_⟩ := b.trace
  have c : CleanRuns m.image h Off v _ 68 := retarget ((a.fresh r).save_clean h (by decide)) run
  exact (((c.trans (CleanRuns.ordinary st1)).trans (CleanRuns.ordinary st2)).trans
    (CleanRuns.ordinary st3)).clean

theorem SecondInsertion.clean (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) : CleanRuns m.image h Off v u 144 := by
  have tab := b.table
  have c1 : CleanRuns m.image h Off v t 97 := retarget (b.pair.clean a r) b.front
  have hoff := hash_outside t _ (.inl rfl)
    (by rw [tab.header]; exact .inr (.inr (.inr (.inr (.inl (by decide))))))
  have c2 : CleanRuns m.image h Off t u 47 :=
    retarget (insert_empty_clean b.pair.pc b.pair.mode tab.ready tab.table h hoff) b.run
  exact c1.trans c2

/-- NAMED INPUT. The run from the loaded state to the first seek on frame 514 is clean. -/
def ThirdClean (m : Mode) (h : Hash) (s : MachineState) : Prop :=
  ∀ v i, Runs m h s v (205+i) (499+i) 2 → ThirdSeek m h s v → Clean m.image h Off s (205+i)

theorem FourthSeek.clean (f : FourthSeek m h s y k) (r : Loaded m h seed ra sp s)
    (hc : ThirdClean m h s) : CleanRuns m.image h Off s y (312+k) := by
  obtain ⟨v,_,_,i,j,_,_,hk,front,a,run,_,up,_,down,_⟩ := f.trace
  have c1 : CleanRuns m.image h Off s v (205+i) := retarget (hc v i front a) front
  obtain ⟨_,_,_,c⟩ := a.entry_clean r
  have c2 : CleanRuns m.image h Off v _ 68 := retarget c.clean run
  have all := ((c1.trans c2).trans (CleanRuns.ordinary up)).trans (CleanRuns.ordinary down)
  have e : 205 + i + 68 + (j + 21) + 18 = 312 + k := by omega
  exact e ▸ all

theorem Loaded.fifth_clean (r : Loaded m h seed ra sp s) (hc : ThirdClean m h s) :
    ∃ v t u z k, Runs m h s z (603+k) (1485+k) 6 ∧ k ≤ 30 ∧
      FourthSeek m h s v k ∧ SecondInsertion m h s v t u ∧ FifthSeek m h s t u z ∧
      CleanRuns m.image h Off s z (603+k) := by
  obtain ⟨v,t,u,z,k,run,le,_,a,b,path,f⟩ := r.fifth_seek
  refine ⟨v,t,u,z,k,run,le,a,b,f,?_⟩
  obtain ⟨_,_,_,c⟩ := b.fifth_clean a r
  have c3 : CleanRuns m.image h Off u z 147 := retarget c.clean path
  have all := ((a.clean r hc).trans (b.clean a r)).trans c3
  have e : 312 + k + 144 + 147 = 603 + k := by omega
  exact e ▸ all

#print axioms FreshTip.save_clean
#print axioms ThirdSeek.entry_clean
#print axioms FourthSeek.entry_clean
#print axioms SecondPair.clean
#print axioms SecondInsertion.clean
#print axioms FourthSeek.clean
#print axioms Loaded.fifth_clean
end Alias29.U2752.HT3.Launch
