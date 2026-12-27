import HT3Matched2752

/-! Read a matched record after the empty twin scan. The unchanged
memory outside the packet, the record and END is part of the result. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s u v : MachineState}

variable {l r dest base : Word} {a : BitVec 256} {p : Nat}

/-- Four stored doublewords, parameterized by the parent modulus. -/
structure JoinedRecord (u : MachineState) (dest l r : Word) (a : BitVec 256) (p : Nat) : Prop where
  lo : u.getMem dest = a.extractLsb' 0 64
  hi : u.getMem (dest + 8) = TopHash.high a
  left : extractWord32 (u.getMem (dest + 16)) 0 = l.truncate 32
  right : extractWord32 (u.getMem (dest + 16)) 1 = r.truncate 32
  label : (extractWord32 (u.getMem (dest + 24)) 0).toNat = a.toNat % 2^120 % p
  twin : extractWord32 (u.getMem (dest + 24)) 1 = 0

theorem JoinedRecord.zero (e : JoinedRecord u dest l r a 1) : TopSeek.label u dest = 0 := by
  have z := e.label
  rw [Nat.mod_one] at z
  have clear : extractWord32 (u.getMem (dest + 24)) 0 = 0 := BitVec.eq_of_toNat_eq z
  change (extractWord32 (u.getMem (dest + 24)) 0).zeroExtend 64 = 0
  rw [clear]; rfl

theorem JoinedRecord.move (e : JoinedRecord u dest l r a p)
    (keep : ∀ q ∈ [dest,dest+8,dest+16,dest+24], v.getMem q = u.getMem q) :
    JoinedRecord v dest l r a p := by
  obtain ⟨lo,hi,left,right,lab,twin⟩ := e
  constructor <;> simp only [keep dest (by simp),keep (dest+8) (by simp),
    keep (dest+16) (by simp),keep (dest+24) (by simp)] <;> assumption

structure EmptyUpdate (s u : MachineState) (dest l r : Word) (a : BitVec 256) (p : Nat) : Prop where
  start : TopHash.start u = dest
  finish : (TopHash.slot u).toNat = dest.toNat + 32
  record : JoinedRecord u dest l r a p
  tree : u.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q : Word, q ≠ s.getReg .x4 → (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) →
    (q.toNat < dest.toNat ∨ dest.toNat + 32 ≤ q.toNat) → u.getMem q = s.getMem q

/-- An empty twin scan starts and stops at the same address. This
recovers the original slot even from a trace carrying only START. -/
theorem empty_slot (out : Matched.Inserted base s u a 0 p) :
    TopHash.slot s = TopHash.start u := by
  obtain ⟨x,fresh,_⟩ := out.scan
  have count := fresh.layout.entries
  rw [fresh.cursor,fresh.record] at count
  rw [out.startEq]
  exact BitVec.eq_of_toNat_eq (by simpa using count.symm)

theorem read_empty (out : Matched.Inserted base s u a 0 p) (pos : TopHash.slot s = dest)
    (left : s.getReg .x17 = l) (right : s.getReg .x18 = r)
    (node : 0x2060 ≤ (s.getReg .x4).toNat) :
    EmptyUpdate s u dest l r a p := by
  obtain ⟨x,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,rest⟩ := done.scan
  obtain ⟨y,parsed,slot,entry⟩ := fresh.saved
  have read (q : Word) (ne : q ≠ s.getReg .x4) : u.getMem q = x.getMem q := by
    rw [rest q (by rw [fresh.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same q
    · omega
  have dst := slot.trans pos
  have old := (empty_slot out).symm.trans pos
  have before := fresh.layout.before
  rw [fresh.frame,fresh.cursor,← out.startEq,old] at before
  have room := fresh.layout.room
  rw [fresh.record,pos] at room
  have low : 0x2060 ≤ dest.toNat := by omega
  have value : JoinedRecord x dest l r a p := by
    have lo := entry.lo
    have hi := entry.hi
    have cl := entry.left
    have cr := entry.right
    have lab := entry.label
    have twin := entry.twin
    rw [dst] at lo hi cl cr lab twin
    rw [left] at cl
    rw [right] at cr
    exact ⟨lo,hi,cl,cr,lab,twin⟩
  refine ⟨old,by rw [out.endEq,pos],value.move ?_,?_,?_⟩
  · intro q hq
    apply read
    have lim : MEMORY_BYTES < 2^64 := by decide
    have above (d : Word) (hd : d.toNat ≤ 24) : dest + d ≠ s.getReg .x4 := by
      intro e
      have eq := congrArg BitVec.toNat e
      rw [BitVec.toNat_add_of_lt (by omega)] at eq
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact fun e => by rw [e] at before; omega
    all_goals exact above _ (by decide)
  · rw [read _ (by intro e; rw [← e] at node; exact absurd node (by decide)),
      entry.mem _ (.inl (by rw [dst]; exact lt_of_lt_of_le (by decide) low)),parsed.tree]
  · intro q ne away far
    rw [read q ne,entry.mem q (by rw [dst]; exact far),parsed.mem q away]

#print axioms JoinedRecord.zero
#print axioms JoinedRecord.move
#print axioms empty_slot
#print axioms read_empty
end Alias29.U2752.HT3.Launch
