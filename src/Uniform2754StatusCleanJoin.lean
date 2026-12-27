import HT3LaunchFifth2752
import Uniform2754StatusFrameHeaders
/-!
# Status §2.3, per-hash route: clean twins of the lazy joins after the second insertion

Each twin restates a segment lemma on main with its count, adding `CleanRuns … Off` from the
segment's start state to its end state (every HASH in the segment is outside L, A and M).
The clean form is rebuilt from the public pieces of each proof and moved onto the segment's own
end state by `retarget`.

* `insert_empty_clean`: the matched handler with an empty destination (43 + 4 steps) is clean
  when its pair packet is outside.
* `ReturningRight.insert_clean`: one lazy join (25 + 47 steps) is clean when the low twelve bits
  of the node's header word are 512 or 256.
* `SecondInsertion.insert128_clean`: the join of frames 256 and 257 into 128 (72 steps).
* `SecondInsertion.fifth_clean`: from that join to the fifth tip seek (147 steps).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns Clean retarget pathAll_hQuery clean_of_sim)
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses.HT3Words (hash_outside)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}
  {node up dest l r : Word} {p : Nat}

/-- The matched handler with an empty destination, as in `insert_empty`, is clean. -/
theorem insert_empty_clean (pc : t.pc = loc (seek m) 99) (mode : t.getReg .x7 = 0)
    (ports : TopHash.PairReady t) (space : Matched.Table t 0 p) (h : Hash)
    (hoff : Off (TopHash.packet (TopHash.pairWords t))) :
    Clean m.image h Off t 47 := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  obtain ⟨v,clean,_,atScan,saved⟩ := clean_of_sim (h := h) (cost := ⟨43,190,1,1⟩)
    (Post := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) (pathAll_hQuery _ hoff)
  have fresh := Matched.fresh space saved
  have scan : v.pc = TopCombine.loc (LeafAll.caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,steps,_⟩ := empty_twins fresh.layout code.twins scan (fresh.mode.trans mode)
  exact (clean.trans (CleanRuns.ordinary steps)).clean

theorem ReturningRight.insert_clean (a : ReturningRight m s node l r)
    (e : EmptyParent s node up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16) (h : Hash)
    (hdr : (s.getMem (node+32)).toNat % 4096 = 512 ∨ (s.getMem (node+32)).toNat % 4096 = 256) :
    ∃ t u, Runs m h s u 72 219 1 ∧ LazyJoin m h s t u node up dest l r p ∧
      CleanRuns m.image h Off s u 72 := by
  obtain ⟨t,u,run,j⟩ := a.insert e left right h
  refine ⟨t,u,run,j,retarget ?_ run⟩
  obtain ⟨t',front,b⟩ := a.pair
  obtain ⟨ports,space,_,_⟩ := e.prepare b left right
  have ne : node + 32 ≠ node + 24 := fun e => absurd ((BitVec.add_right_inj _).mp e) (by decide)
  have hd : TopHash.header t' = s.getMem (node+32) := by
    rw [TopHash.header, b.frame, b.keep _ ne]
  have hoff := hash_outside t' _ (.inl rfl) (by
    rw [hd]
    rcases hdr with x | x
    · exact .inr (.inr (.inr (.inr (.inl x))))
    · exact .inr (.inr (.inl x)))
  exact Uniform2754.StatusPath.Clean.steps front (insert_empty_clean b.pc b.mode ports space h hoff)

theorem SecondInsertion.insert128_clean (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ w x, Runs m h u x 72 219 1 ∧ Insert128 m h s t u w x ∧ CleanRuns m.image h Off u x 72 := by
  obtain ⟨w,x,run,j⟩ := b.insert128 a r
  refine ⟨w,x,run,j,retarget ?_ run⟩
  obtain ⟨table,header⟩ := (b.live a).table128 r
  obtain ⟨_,_,_,_,c⟩ := (b.returning a).insert_clean table (by constructor <;> decide)
    (by constructor <;> decide) h (by rw [header]; decide)
  exact c.clean

theorem SecondInsertion.fifth_clean (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ z, Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z ∧ CleanRuns m.image h Off u z 147 := by
  obtain ⟨z,run,f⟩ := b.fifth a r
  refine ⟨z,run,f,retarget ?_ run⟩
  obtain ⟨_,x,_,_,_,ins,_,st1,_,_,st2,_,st3,_,st4,_,_⟩ := f.trace
  obtain ⟨_,_,_,_,c⟩ := b.insert128_clean a r
  have cx : CleanRuns m.image h Off u x 72 := retarget c.clean ins
  exact ((((cx.trans (CleanRuns.ordinary st1)).trans (CleanRuns.ordinary st2)).trans
    (CleanRuns.ordinary st3)).trans (CleanRuns.ordinary st4)).clean

#print axioms insert_empty_clean
#print axioms ReturningRight.insert_clean
#print axioms SecondInsertion.insert128_clean
#print axioms SecondInsertion.fifth_clean
end Alias29.U2752.HT3.Launch
