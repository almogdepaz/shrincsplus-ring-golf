import HT3LaunchSecondTable2752

/-! Insert the first parent record in frame 257 and return to resume.
The two fixed HASH calls start at the actual seek on frame 515. -/
namespace Alias29.U2752.HT3.Launch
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
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

/-- Cost of the matched handler with an empty destination in lazy mode. -/
theorem insert_empty {p : Nat} (pc : t.pc = loc (seek m) 99) (mode : t.getReg .x7 = 0)
    (ports : TopHash.PairReady t) (space : Matched.Table t 0 p) (h : Hash) :
    ∃ u, Runs m h t u 47 194 1 ∧ u.pc = loc (seek m) 18 ∧
      Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 p := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t v 43 190 1 := path
  have fresh : Matched.Fresh t v (parentAnswer h t) 0 p := Matched.fresh space saved
  have scan : v.pc = TopCombine.loc (LeafAll.caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,steps,done⟩ := empty_twins fresh.layout code.twins scan (fresh.mode.trans mode)
  have out := Matched.insert space fresh done
  refine ⟨u,LeafAll.join run (LeafAll.steps steps),?_,out⟩
  rw [out.pc,mode,Matched.destination,if_pos rfl]
  cases m <;> rfl

structure SecondRecord (u : MachineState) (a : BitVec 256) : Prop where
  value : (u.getMem 0x48f7f8).toNat + 2^64 * (u.getMem (0x48f7f8 + 8)).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  left : extractWord32 (u.getMem (0x48f7f8 + 16)) 0 = 0x4bbe20
  right : extractWord32 (u.getMem (0x48f7f8 + 16)) 1 = 0x4bbf88
  label : (extractWord32 (u.getMem (0x48f7f8 + 24)) 0).toNat = 0
  twin : extractWord32 (u.getMem (0x48f7f8 + 24)) 1 = 0

structure PairReturn (m : Mode) (v u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = loc (seek m) 18
  frame : u.getReg .x4 = addr 257
  mode : u.getReg .x7 = 0
  parent : field u 20 = addr 128
  step : word u (addr 257) 24 = 1
  cursor : word u (addr 257) 28 = 0x4bbe40
  start : word u (addr 257) 0 = 0x48f7f8
  finish : (TopHash.slot u).toNat = 0x48f818
  record : SecondRecord u a
  tree : u.getMem 0x2008 = v.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = v.getReg i
  keep : ∀ p, fourthSafe p → p ≠ addr 257 →
    (p.toNat < 0x48f7f8 ∨ 0x48f818 ≤ p.toNat) → u.getMem p = v.getMem p

structure SecondInsertion (m : Mode) (h : Hash) (s v t u : MachineState) : Prop
    extends PairReturn m v u (parentAnswer h t) where
  front : Runs m h v t 97 244 1
  pair : SecondPair m h s v t
  table : SecondTable t
  words : TopHash.pairWords t = secondWords h s
  run : Runs m h t u 47 194 1
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 1

theorem SecondInsertion.marks (b : SecondInsertion m h s v t u) :
    ∀ p, Retained.Bank p → u.getMem p = v.getMem p := by
  intro p bank
  have lo := bank.1
  refine b.keep p ⟨.inr (by omega),.inr (by omega),?_,?_⟩ ?_ (.inr (by omega)) <;>
    rintro rfl <;> exact absurd lo (by decide)

private theorem read_parent {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (pc : u.pc = loc (seek m) 18) (out : Matched.Inserted (LeafAll.caller m) t u a 0 1) :
    PairReturn m v u a := by
  have frame := (out.regs .x4 (by decide)).trans b.frame
  obtain ⟨x,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,rest⟩ := done.scan
  obtain ⟨y,parsed,slot,entry⟩ := fresh.saved
  have read (p : Word) (ne : p ≠ addr 257) : u.getMem p = x.getMem p := by
    rw [rest p (by rw [fresh.frame,b.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same p
    · omega
  have pos := slot.trans tab.slot
  have back (p : Word) (ne : p ≠ addr 257) (lo : 0x2060 ≤ p.toNat)
      (far : p.toNat < 0x48f7f8 ∨ 0x48f818 ≤ p.toNat) : u.getMem p = t.getMem p := by
    rw [read p ne,entry.mem p (by rw [pos]; exact far),parsed.mem p (.inr lo)]
  refine ⟨pc,frame,(out.regs _ (by decide)).trans b.mode,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [field,frame,word,back _ (by decide) (by decide) (by decide)]
    have q := tab.parent
    rw [TopHash.parent,b.frame] at q
    exact q
  · rw [word,back _ (by decide) (by decide) (by decide)]; exact b.step
  · rw [word,back _ (by decide) (by decide) (by decide)]; exact b.cursor
  · have start := out.startEq.trans tab.start
    rw [TopHash.start,frame] at start
    exact start
  · rw [out.endEq,tab.slot]; rfl
  · have val := entry.value
    have left := entry.left
    have right := entry.right
    have lab := entry.label
    have twin := entry.twin
    rw [pos] at val left right lab twin
    rw [b.left] at left
    rw [b.right] at right
    rw [Nat.mod_one] at lab
    constructor
    · rw [read _ (by decide),read _ (by decide)]; exact val
    · rw [read _ (by decide)]; exact left
    · rw [read _ (by decide)]; exact right
    · rw [read _ (by decide)]; exact lab
    · rw [read _ (by decide)]; exact twin
  · rw [read _ (by decide),entry.mem _ (.inl (by rw [pos]; decide)),parsed.tree,b.tree]
  · intro i hi
    refine Eq.trans ?_ (b.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)
  · intro p safe ne far
    rw [read p ne,entry.mem p (by rw [pos]; exact far),parsed.mem p safe.1,b.keep p safe]

theorem FourthSeek.second_insert (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ t u, Runs m h v u 144 438 2 ∧ SecondInsertion m h s v t u := by
  obtain ⟨t,path,b⟩ := a.second_pair r
  have tab := b.table a r
  have words := b.words a tab
  obtain ⟨u,run,pc,out⟩ := insert_empty b.pc b.mode tab.ready tab.table h
  exact ⟨t,u,LeafAll.join path run,read_parent b tab pc out,path,b,tab,words,run,out⟩

#print axioms insert_empty
#print axioms SecondInsertion.marks
#print axioms FourthSeek.second_insert
end Alias29.U2752.HT3.Launch
