import HT3LaunchGroupLoaded2752
import Uniform2754StatusCleanFirst
/-!
# Status §2.3, per-hash route: the four-tip group to the frame-64 comparison is clean

Clean twins, with the counts of main, of `HT3LaunchGroup*2752`:

* `live_header`, `live_leaf`: at a `LiveHeap` state whose writes leave `addr j + 32` untouched, the
  frame header word has low twelve bits 512 or 256 (256 for a leaf frame).
* `tip_clean` (72), `join_clean` (72), `pair_clean` (255), `four_clean` (639).
* `run129_clean`, `decide64_clean`: the group at 129 from the fifth seek (639; 664 with the
  comparison).
* `Loaded.compare64_clean`: from the loaded state to the frame-64 comparison (1267 + k), from the
  named input `FirstHeader`.

`pairHeads` and `groupHeads` collect the untouched header words. They are decidable and hold at
the actual group (`heads129`, by `decide +kernel`).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean retarget path_prefix)
open Uniform2754.StatusPath.Mark (Off)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp d l r : Word} {w ws : List Word} {j p : Nat}

theorem live_header (live : LiveHeap s u w) (root : Loaded m h seed ra sp s) (link : 0xb2000 ∉ w)
    (lo : 1 ≤ j) (hi : j < 824) (ut : untouched w (addr j + 32)) :
    (u.getMem (addr j + 32)).toNat % 4096 = 512 ∨ (u.getMem (addr j + 32)).toNat % 4096 = 256 := by
  obtain ⟨_,_,_,_,_,y,heap,mem⟩ := live.installed root link
  rw [mem _ ut, (heap.readback j lo hi).header]
  exact StatusClean.frame_header_low _ _ _

theorem live_leaf (live : LiveHeap s u w) (root : Loaded m h seed ra sp s) (link : 0xb2000 ∉ w)
    (lo : 412 ≤ j) (hi : j < 824) (ut : untouched w (addr j + 32)) :
    (u.getMem (addr j + 32)).toNat % 4096 = 256 := by
  obtain ⟨_,_,_,_,_,y,heap,mem⟩ := live.installed root link
  rw [mem _ ut, (heap.readback j (by omega) hi).header]
  unfold Frames.header
  rw [if_neg (by omega)]
  exact StatusClean.leaf_low _

theorem tip_clean (a : Seeking m s u w j) (root : Loaded m h seed ra sp s) (ok : tipAt w j d)
    (ut : untouched w (addr j + 32)) (tip : Tip m h s u v w j d) :
    CleanRuns m.image h Off u v 72 := by
  obtain ⟨_,run,_,st,_⟩ := tip.trace
  have hd := live_leaf a.live root a.link ok.2.1 ok.1.2.1 ut
  exact (retarget ((fresh a root ok).save_clean h hd) run).trans (CleanRuns.ordinary st)

theorem join_clean (b : Built m s u v w ws (2*j+1) r) (root : Loaded m h seed ra sp s)
    (pending : Waiting v j l 0) (z : TopSeek.label v r = 0) (ok : emptyAt (ws ++ w) j d p)
    (ut : untouched (ws ++ w) (addr j + 32)) (run : Runs m h v x 72 219 1) :
    CleanRuns m.image h Off v x 72 := by
  have inputs := table b.live root b.link ok
  have left := slot_span pending.slot
  have right := slot_span b.slot
  have hd := live_header b.live root b.link (by have := ok.1; omega) ok.2.1 ut
  obtain ⟨_,_,_,_,c⟩ := (b.returning pending z ok.1).insert_clean inputs
    ⟨left.lo,le_trans (by omega) left.hi,left.align⟩
    ⟨right.lo,le_trans (by omega) right.hi,right.align⟩ h hd
  exact retarget c.clean run

/-- The header words read by one pair: the two tips and the join. -/
def pairHeads (w : List Word) (j : Nat) : Prop :=
  untouched w (addr (2*j) + 32) ∧ untouched (rightWrites w j) (addr (2*j+1) + 32) ∧
    untouched ([addr (2*j+1)] ++ rightWrites w j) (addr j + 32)

theorem pair_clean (a : Seeking m s u w (2*j)) (root : Loaded m h seed ra sp s)
    (ok : pairOK w j l r d) (hh : pairHeads w j) (pr : PairRun m h s u v w j l r d) :
    CleanRuns m.image h Off u v 255 := by
  obtain ⟨left,_,right,keep,table,_,_⟩ := ok
  obtain ⟨_,_,_,_,_,first,steps,across,_,last,run,_⟩ := pr.trace
  have c1 := tip_clean a root left hh.1 first
  have c3 := tip_clean across.next root right hh.2.1 last
  have pending := across.pending.move last.preserved keep
  have c4 := join_clean last.toBuilt root pending last.record.zero table hh.2.2 run
  exact ((c1.trans (CleanRuns.ordinary steps)).trans c3).trans c4

/-- The header words read by one group: two pairs and the join. -/
def groupHeads (w : List Word) (j : Nat) : Prop :=
  pairHeads w (2*j) ∧ pairHeads (middle w j) (2*j+1) ∧
    untouched (pairWrites (2*j+1) ++ middle w j) (addr j + 32)

theorem four_clean {dd : Addresses} (a : Seeking m s u w (2*(2*j)))
    (root : Loaded m h seed ra sp s) (ok : groupOK w j dd p) (hh : groupHeads w j)
    (fr : FourRun m h s u v w j dd p) : CleanRuns m.image h Off u v 639 := by
  obtain ⟨left,_,_,_,right,keep,table,_,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,first,steps,both,down,kept,next,_,last,run,_⟩ := fr.trace
  have c1 := pair_clean a root left hh.1 first
  have c4 := pair_clean next root right hh.2.1 last
  have pending := (both.pending.descend kept).move last.preserved keep
  have c5 := join_clean last.toBuilt root pending last.zero table hh.2.2 run
  exact (((c1.trans (CleanRuns.ordinary steps)).trans (CleanRuns.ordinary down)).trans c4).trans c5

theorem heads129 : groupHeads changes516 129 := by
  unfold groupHeads pairHeads
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> unfold untouched <;> decide +kernel

theorem run129_clean (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x, Runs m h v x 639 1668 7 ∧ FourRun m h s v x changes516 129 slots129 16 ∧
      CleanRuns m.image h Off v x 639 := by
  obtain ⟨x,run,g⟩ := run129 a root
  exact ⟨x,run,g,four_clean a.toSeeking root layout129 heads129 g⟩

theorem decide64_clean (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x z, Runs m h v z 664 1693 7 ∧ Decision64 m h s t u v x z ∧
      CleanRuns m.image h Off v z 664 := by
  obtain ⟨x,z,run,dd⟩ := decide64 a root
  exact ⟨x,z,run,dd,(four_clean a.toSeeking root layout129 heads129 dd.before.group).trans
    (CleanRuns.ordinary dd.steps)⟩

/-- A clean run reaches the same count with a different hidden `k`: a prefix if shorter, a
HASH-free extension if longer. -/
theorem clean_reach {a c b k k' : Nat} {y : MachineState}
    (cl : CleanRuns m.image h Off s y (a+k')) (p : Runs m h s y (a+k') (c+k') b)
    (q : Runs m h s v (a+k) (c+k) b) : Clean m.image h Off s (a+k) := by
  rcases le_total k k' with le | le
  · have e : a + k + (k' - k) = a + k' := by omega
    exact ⟨path_prefix (a+k) s (k'-k) (e ▸ cl.clean.path)⟩
  · have g := zero_clean (runs_sub (k := k-k') (d := k-k') (e := 0) p
      (runs_cast q (by omega) (by omega) rfl)) Off
    have e : a + k' + (k - k') = a + k := by omega
    exact (e ▸ cl.trans g).clean

theorem Loaded.compare64_clean (root : Loaded m h seed ra sp s) (hf : FirstHeader m h s) :
    ∃ t u v x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧
      Runs m h s v (603+k) (1485+k) 6 ∧ Runs m h v z 664 1693 7 ∧
      Decision64 m h s t u v x z ∧ CleanRuns m.image h Off s z (1267+k) := by
  obtain ⟨t,u,v,x,z,k,run,le,front,path,out⟩ := root.compare64
  refine ⟨t,u,v,x,z,k,run,le,front,path,out,?_⟩
  obtain ⟨_,_,_,_,k',run',_,_,_,_,c'⟩ := root.fifth_clean_header hf
  have c1 : CleanRuns m.image h Off s v (603+k) :=
    retarget (clean_reach (a := 603) (c := 1485) c' run' front) front
  have c2 := (four_clean out.before.seek.toSeeking root layout129 heads129 out.before.group).trans
    (CleanRuns.ordinary out.steps)
  have e : 603 + k + (639 + 25) = 1267 + k := by omega
  exact e ▸ c1.trans c2

#print axioms live_header
#print axioms tip_clean
#print axioms join_clean
#print axioms pair_clean
#print axioms four_clean
#print axioms heads129
#print axioms run129_clean
#print axioms decide64_clean
#print axioms clean_reach
#print axioms Loaded.compare64_clean
end Alias29.U2752.HT3.Launch.Group
