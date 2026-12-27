import HT3LaunchReturnSource2752

/-! Track heap changes relative to the first seek on frame 256.
Each completed return extends the list of changed doublewords. -/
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
  {seed : BitVec 128} {ra sp : Word} {k : Nat} {writes : List Word}

/-- The list describes stores to the triple buffer, frame area and
saved-link area only. Packet and list records lie outside this interval. -/
structure LiveHeap (s u : MachineState) (writes : List Word) : Prop where
  tree : u.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = s.getReg i
  keep : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 → q ∉ writes → u.getMem q = s.getMem q

def changes128 : List Word :=
  [addr 513,addr 256,addr 256 + 24,addr 128 + 24,addr 514,addr 257 + 24,addr 515,addr 257]

theorem SecondInsertion.live (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    LiveHeap s u changes128 := by
  refine ⟨b.tree.trans a.tree,?_,?_⟩
  · intro i hi
    refine (b.regs i hi).trans ?_
    rcases List.mem_cons.mp hi with rfl|rest
    · exact a.stack
    · exact a.regs i rest
  · intro q lo hi safe
    have ne (p : Word) (hp : p ∈ changes128) : q ≠ p := fun eq => safe (eq ▸ hp)
    exact (b.keep q ⟨.inr (by omega),.inl (by omega),ne _ (by decide),ne _ (by decide)⟩
      (ne _ (by decide)) (.inl (by omega))).trans
        (a.keep q ⟨lo,hi,ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩
          (ne _ (by decide)) (ne _ (by decide)))

theorem LiveHeap.join {node up dest l r : Word} {p : Nat}
    (live : LiveHeap s u writes) (j : LazyJoin m h u t v node up dest l r p)
    (high : 0xb2010 ≤ dest.toNat) : LiveHeap s v (node :: (node+24) :: writes) := by
  refine ⟨j.tree.trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact j.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (j.keep q safe.1 safe.2.1 (.inr (by omega)) (.inl (by omega))).trans
      (live.keep q lo hi safe.2.2)

theorem LiveHeap.zero {node : Word} (live : LiveHeap s u writes) (ret : AfterZero node u v)
    (span : TopHash.Span node 64) : LiveHeap s v ((node+24) :: writes) := by
  refine ⟨(ret.keep _ (span.ne 24 0x2008 (by decide) (by decide)).symm).trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ret.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (ret.keep q safe.1).trans (live.keep q lo hi safe.2)

theorem LiveHeap.descend (live : LiveHeap s u writes) (kept : Kept u v) :
    LiveHeap s v writes := by
  refine ⟨(congrFun kept.mem _).trans live.tree,?_,
    fun q lo hi ne => (congrFun kept.mem q).trans (live.keep q lo hi ne)⟩
  intro i hi
  refine Eq.trans ?_ (live.regs i hi)
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept.regs _ (by decide)

/-- The left tip already updated frame 512 and the cursor at frame
256 before the first seek on frame 256. -/
def untouched (writes : List Word) (q : Word) : Prop :=
  0x92040 ≤ q.toNat ∧ q.toNat < 0x9ee00 ∧ q ∉ addr 512 :: (addr 256+24) :: writes

theorem LiveHeap.installed (live : LiveHeap s u writes) (r : Loaded m h seed ra sp s)
    (link : 0xb2000 ∉ writes) :
    u.getReg .x6 = 0x92040 ∧ u.getReg .x2 = sp ∧ u.getMem 0xb2000 = ra ∧ TopHash.Ports u ∧
      ∃ x y, Frames.Heap 823 x y ∧ ∀ q, untouched writes q → u.getMem q = y.getMem q := by
  obtain ⟨_,_,z,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨x,y,heap,mem⟩ := record.snapshot.init
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : u.getReg i = z.getReg i :=
    (live.regs i (.tail _ hi)).trans (par.retained i hi)
  have ports := record.snapshot.ports
  refine ⟨(reg _ (by decide)).trans record.snapshot.root,(live.regs _ (by decide)).trans r.stack,
    (live.keep _ (by decide) (by decide) link).trans r.link,
    ⟨(reg _ (by decide)).trans ports.mode,(reg _ (by decide)).trans ports.src,
      (reg _ (by decide)).trans ports.bytes,(reg _ (by decide)).trans ports.dst,
      (reg _ (by decide)).trans ports.radix⟩,x,y,heap,?_⟩
  rintro q ⟨lo,hi,safe⟩
  simp only [List.mem_cons,not_or] at safe
  exact (live.keep q (by omega) (by omega) safe.2.2).trans
    ((par.keep q safe.1 safe.2.1).trans (mem q lo hi))

theorem live_word (mem : ∀ q, untouched writes q → u.getMem q = v.getMem q)
    (i off : Nat) (al : (addr i).toNat % 8 = 0)
    (safe : untouched writes (addr i + alignToDword (BitVec.ofNat 64 off))) :
    word u (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
  rw [← word_eq_getWord32 al,word,word,mem _ safe]

#print axioms SecondInsertion.live
#print axioms LiveHeap.join
#print axioms LiveHeap.zero
#print axioms LiveHeap.descend
#print axioms LiveHeap.installed
#print axioms live_word
end Alias29.U2752.HT3.Launch
