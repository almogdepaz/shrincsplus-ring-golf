import HT3LaunchRefillMatchLoaded2752
import HT3PendingScan2752
import HT3MatchedFields2752

/-! Execute the matched handler with n previous records in lazy mode.
The same pre-insertion list determines the scan, flags and variable price. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {n p : Nat}

structure PairAppend (m : Mode) (h : Hash) (t v u : MachineState) (n p : Nat) : Prop where
  table : Matched.Table t n p
  front : Runs m h t v 43 190 1
  fresh : Matched.Fresh t v (parentAnswer h t) n p
  scan : Steps m.image v (scanSteps v n) (scanSteps v n) u
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) n p
  record : Matched.Record t u (parentAnswer h t) p
  twins : Matched.Twins t u (parentAnswer h t) n
  pc : u.pc = loc (seek m) 18
  mode : u.getReg .x7 = 0
  tree : u.getMem 0x2008 = t.getMem 0x2008

theorem append_pair (pc : t.pc = loc (seek m) 99) (mode : t.getReg .x7 = 0)
    (ready : TopHash.PairReady t) (table : Matched.Table t n p) (h : Hash) :
    ∃ v u, PairAppend m h t v u n p := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have sim := ready.saved code.hash here table.space table.fit table.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have fresh : Matched.Fresh t v (parentAnswer h t) n p := Matched.fresh table saved
  have start : v.pc = TopCombine.loc (LeafAll.caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,steps,done⟩ := fresh.layout.lazy_run code.twins start (fresh.mode.trans mode)
  have out := Matched.insert table fresh done
  obtain ⟨record,twins⟩ := out.fields table
  refine ⟨v,u,table,path,fresh,steps,out,record,twins,?_,(out.regs _ (by decide)).trans mode,?_⟩
  · rw [out.pc,mode,Matched.destination,if_pos rfl]
    cases m <;> rfl
  obtain ⟨_,parsed,dest,entry⟩ := fresh.saved
  obtain ⟨_,scan,_,rest⟩ := done.scan
  have lo := table.space.nodeFrame.lo
  have sep := table.before
  have count := table.count
  have lim := table.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have q : (0x2008 : Word).toNat = 0x2008 := rfl
  have old : v.getMem 0x2008 = t.getMem 0x2008 := by
    rw [entry.mem _ (.inl (by rw [dest]; omega)),parsed.tree]
  rw [rest _ (by rw [fresh.frame]; intro e; rw [← e] at lo; exact absurd lo (by decide))]
  rcases scan with ⟨_,_,same⟩ | ⟨i,lt,_,_,_,mark⟩
  · exact (same _).trans old
  have pos := fresh.layout.slot_bound lt
  rw [fresh.cursor] at pos
  have far (a : Word) (l : (TopHash.start t).toNat ≤ a.toNat)
      (r : a.toNat ≤ (TopHash.slot t).toNat) : 0x2008 ≠ a+24 := by
    intro eq
    have n24 : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at q
    omega
  rw [mark,fresh.record,if_neg (far _ (by omega) le_rfl),
    if_neg (far _ (by omega) (by omega)),old]

theorem PairAppend.run (b : PairAppend m h t v u n p) :
    Runs m h t u (43 + scanSteps v n) (190 + scanSteps v n) 1 :=
  LeafAll.join b.front (LeafAll.steps b.scan)

theorem PairAppend.keep (b : PairAppend m h t v u n p) (q : Word)
    (ne : q ≠ t.getReg .x4) (low : 0x2060 ≤ q.toNat)
    (away : q.toNat < (TopHash.start t).toNat ∨ (TopHash.slot t).toNat+32 ≤ q.toNat) :
    u.getMem q = t.getMem q :=
  PendingRead.insertion_keeps b.table b.inserted q (.inr low) ne away

/-- Price the one-entry scan using the original record and the new answer. -/
theorem PairAppend.price (b : PairAppend m h t v u 1 p) :
    scanSteps v 1 =
      if t.getMem (TopHash.start t) ≠ (parentAnswer h t).extractLsb' 0 64 then 9
      else if t.getMem (TopHash.start t+8) ≠ TopHash.high (parentAnswer h t) then 11 else 12 := by
  obtain ⟨_,data,pos,e⟩ := b.fresh.saved
  have count := b.table.count
  have node := b.table.space.nodeFrame.lo
  have lo := b.table.before
  have upper := b.table.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have eight : (8 : Word).toNat = 8 := rfl
  have next : (TopHash.start t + 8).toNat = (TopHash.start t).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt (by omega),eight]
  rw [scanSteps,TopTwins.scanCost,TopTwins.scanCost,TopTwins.missCost,TopTwins.slot_zero,
    b.fresh.cursor,b.fresh.low,b.fresh.highWord,e.mem _ (.inl (by rw [pos]; omega)),
    e.mem _ (.inl (by rw [pos]; omega)),data.mem _ (.inr (by omega)),data.mem _ (.inr (by omega))]
  split_ifs <;> first | rfl | tauto

theorem PairAppend.cost (b : PairAppend m h t v u 1 p) :
    scanSteps v 1 = 9 ∨ scanSteps v 1 = 11 ∨ scanSteps v 1 = 12 := by
  rw [b.price]
  split_ifs <;> simp

#print axioms append_pair
#print axioms PairAppend.run
#print axioms PairAppend.keep
#print axioms PairAppend.price
#print axioms PairAppend.cost
end Alias29.U2752.HT3.Launch.Group
