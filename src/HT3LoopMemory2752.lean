import HT3LoopMeta2752

/-! The record writes and twin marks cannot change earlier output
pointers. Use the updated slot flags when rebuilding the list. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopBatch.Next (Entries Ready)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j z : Nat} {xs : Items} {a : BitVec 256}

private theorem dword (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (q : Word) (pkt : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) (row : q ≠ s.getReg .x4)
    (away : q.toNat < (start s).toNat ∨ (slot s).toNat+32 ≤ q.toNat) :
    t.getMem q = s.getMem q := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have count := h.count
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have diff (p : Word) (ge : (start s).toNat ≤ p.toNat) (le : p.toNat ≤ (slot s).toNat) :
      q ≠ p + 24 := by
    intro eq
    have width : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at away
    omega
  rw [mem _ (by rw [f.frame]; exact row)]
  have orig : v.getMem q = s.getMem q := by
    rw [e.mem _ (by rw [pos]; omega),data.mem _ pkt]
  rcases result with ⟨_,_,same⟩ | ⟨k,lt,_,_,_,mark⟩
  · rw [same,orig]
  · have addr := f.layout.slot_bound lt
    rw [f.cursor] at addr
    rw [mark,f.record,if_neg (diff _ (by omega) le_rfl),if_neg (diff _ (by omega) (by omega)),orig]

/-- The memory facts needed to append a new pointer do not depend
on how the branch to use was encoded. -/
structure InsertFrame (s t : MachineState) : Prop where
  regs : RegsPreserved Matched.changed s t
  startEq : start t = start s
  endEq : (slot t).toNat = (slot s).toNat + 32
  cursor : TopCombine.used t = TopCombine.used s
  mem : ∀ q : Word, (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) → q ≠ s.getReg .x4 →
    (q.toNat < (start s).toNat ∨ (slot s).toNat+32 ≤ q.toNat) → t.getMem q = s.getMem q

private theorem insert_word (h : Bounds g p m) (v : Live g p m n s xs i j)
    (out : InsertFrame s t)
    (valid : Valid z) (pkt : z+4 ≤ 0x2000 ∨ 0x2060 ≤ z)
    (ne : z ≠ g.f+4) (away : z < g.a ∨ g.d ≤ z) :
    read t z = read s z := by
  have fk := g.frame.2.2
  have ka := g.children.2
  have ad := g.slots.2
  have cap := g.array.2
  have ptr := v.cur.ready.ctl.frame
  have align := h.aligned.1
  have aa := h.aligned.2
  have size := valid.2
  have al := valid.1
  have first : start s = w g.a := by
    rw [startRead _ _ align (by omega) ptr,v.cur.ready.data.start]
  by_cases eq : z = g.f
  · subst z
    have e := out.startEq
    rw [startRead _ _ align (by omega) ((out.regs _ (by decide)).trans ptr),
      startRead _ _ align (by omega) ptr] at e
    have low (x : MachineState) : read x g.f < 2^32 := (x.getWord32 _).isLt
    rw [← BitVec.toNat_inj,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := low t; omega),
      Nat.mod_eq_of_lt (by have := low s; omega)] at e
    exact e
  obtain ⟨table,slotEq,sep⟩ := v.table h
  have pos : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by omega)]
  have different : alignToDword (w z) ≠ s.getReg .x4 := by
    intro same
    rw [same,ptr,small (by omega)] at pos
    omega
  have boundary : (alignToDword (w z)).toNat < (start s).toNat ∨
      (slot s).toNat + 32 ≤ (alignToDword (w z)).toNat := by
    rw [first,slotEq,small (by omega),small (by omega)]
    omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
    out.mem _ (by omega) different boundary]

private theorem after_use (h : Bounds g p m) (v : Live g p m n s xs i j)
    (ins : InsertFrame s u) (saved : TopCombine.Saved u t (slot s))
    (valid : Valid z) (ne : z ≠ g.f+52) (away : z ≠ g.pos xs) :
    read t z = read u z := by
  have af := h.aligned.1
  have fk := g.frame.2.2
  have ka := g.children.2
  have ad := g.slots.2
  have cap := g.array.2
  have pos := v.cur.valid.2
  have up := valid.2
  have ptr := (ins.regs .x4 (by decide)).trans v.cur.ready.ctl.frame
  have same := saved.keep (w z) (by rw [small (by omega)]; exact valid.1)
  rw [ins.cursor,v.cur.ready.position,ptr,
    show w g.f + 52 = w (g.f+52) from bv_ofNat_add _ _] at same
  apply congrArg BitVec.toNat
  apply same
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]; exact away
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]; exact ne

theorem unchanged_shared (h : Bounds g p m) (v : Live g p m n s xs i j)
    (ins : InsertFrame s u) (saved : TopCombine.Saved u t (slot s)) :
    Keep g s t ∧ (∀ z, Valid z → g.d ≤ z → z < g.pos xs → read t z = read s z) ∧
    read t (g.f+4) = g.a+32*(n+1) := by
  obtain ⟨lo,_,before⟩ := h.parent
  have af := h.aligned.1
  have fk := g.frame.2.2
  have ka := g.children.2
  have ad := g.slots.2
  have cap := g.array.2
  have len := v.cur.room
  have pos : g.d ≤ g.pos xs := Nat.le_add_right _ _
  refine ⟨?_,?_,?_⟩
  · intro z valid pkt e d away
    have diff : z ≠ g.pos xs := by unfold TopBatch.Next.Layout.pos; omega
    exact (after_use h v ins saved valid d diff).trans (insert_word h v ins valid pkt e (by omega))
  · intro z valid ge lt
    exact (after_use h v ins saved valid (by omega) (by omega)).trans
      (insert_word h v ins valid (by omega) (by omega) (.inr ge))
  · rw [after_use h v ins saved (z := g.f+4) ⟨by omega,by omega⟩ (by omega) (by omega)]
    have endEq := ins.endEq
    have ptr := v.cur.ready.ctl.frame
    have size (x : MachineState) : read x (g.f+4) < 2^32 := (x.getWord32 _).isLt
    rw [endRead _ _ af (by omega) ((ins.regs _ (by decide)).trans ptr),
      endRead _ _ af (by omega) ptr,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := size u; omega),
      Nat.mod_eq_of_lt (by have := size s; omega),v.fields.endEq] at endEq
    omega

theorem unchanged (h : Bounds g p m) (v : Live g p m n s xs i j)
    (out : Matched.Appended b s t a n m) :
    Keep g s t ∧ (∀ z, Valid z → g.d ≤ z → z < g.pos xs → read t z = read s z) ∧
    read t (g.f+4) = g.a+32*(n+1) := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have table := (v.table h).1
  exact unchanged_shared h v ⟨ins.regs,ins.startEq,ins.endEq,(ins.cursors table).1,
    dword table ins⟩ saved

#print axioms unchanged
end Alias29.U2752.HT3.Loop
