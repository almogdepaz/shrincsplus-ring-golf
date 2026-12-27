import HT3ResumeState2752

/-! The generic matched-handler path writes one more record and
advances END. The saved cursor and all later batch inputs survive. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open TopHash (start slot)
open Uniform2752.JoinLabel (divisor Fits)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

theorem Active.table (v : Active l s ra n) :
    Matched.Table s n l.modulus ∧ start s = w l.start ∧ slot s = w (l.start+32*n) := by
  have al : l.f%8=0 := by cases l <;> decide
  have hi : l.f ≤ 2^24 := by cases l <;> decide
  have first := (Loop.startRead s l.f al hi v.frame).trans (congrArg w v.header.start)
  have pos := (Loop.endRead s l.f al hi v.frame).trans (congrArg w v.count)
  have par : TopHash.parent s = w l.parent := by
    rw [TopHash.parent,v.frame]
    exact (Loop.field s _ al hi 20).trans (congrArg w v.header.parent)
  have md : TopHash.modulus s = divisor l.modulus := by
    rw [TopHash.modulus,par]
    exact (Loop.field s _ (by cases l <;> decide) (by cases l <;> decide) 12).trans
      (congrArg w v.header.modulus)
  have space : l.start+32*n+32 ≤ 2^24 := by
    have := v.bound
    have : l.start+32*l.cap+32 ≤ 2^24 := by cases l <;> decide
    omega
  have align : l.start%8=0 := by cases l <;> decide
  have lower : 0x2060 ≤ l.start := by cases l <;> decide
  have node : l.f+64 ≤ l.start := by cases l <;> decide
  have parent : l.parent+64 ≤ l.start := by cases l <;> decide
  refine ⟨⟨?_,by rw [v.frame,first]; cases l <;> decide,
    by rw [first,small (by omega)]; exact align,?_,by cases l <;> unfold Fits <;> decide,md⟩,
    first,pos⟩
  · constructor
    · rw [v.frame]; cases l <;> constructor <;> decide
    · rw [par]; cases l <;> constructor <;> decide
    · rw [pos]; constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · rw [v.frame,pos,small hi,small (by omega)]; omega
    · rw [par,pos,small (by omega),small (by omega)]; omega
  · rw [first,pos,small (by omega),small (by omega)]

variable {a : BitVec 256}

theorem kept_insert (v : Active l s ra n) (room : n < l.cap)
    (out : Matched.Inserted b s t a n l.modulus) :
    Kept l s t ∧ read t (l.f+4) = l.start+32*(n+1) := by
  obtain ⟨h,first,pos⟩ := v.table
  have af : l.f%8=0 := by cases l <;> decide
  have hf : l.f+64 ≤ 0xb2000 := by cases l <;> decide
  have above : 0xb2000 < l.start := by cases l <;> decide
  have endAt : l.start+32*l.cap ≤ 2^24 := by cases l <;> decide
  have hi : (slot s).toNat = l.start+32*n := by rw [pos,small (by omega)]
  have lo : (start s).toNat = l.start := by rw [first,small (by omega)]
  have regs : ∀ r ∈ Before.stable, r ∉ Matched.changed := by decide
  have frame := (out.regs .x4 (by decide)).trans v.frame
  refine ⟨⟨fun r hr => out.regs r (regs r hr),out.regs _ (by decide),out.regs _ (by decide),
    PendingRead.insertion_keeps h out _ (by decide) (by rw [v.frame]; cases l <;> decide)
      (.inl (by rw [lo]; exact above)),?_⟩,?_⟩
  · rintro q ⟨p,al,top,diff,_,_,region⟩
    by_cases eq : q = l.f
    · subst q
      have same := out.startEq
      rw [Loop.startRead _ _ af (by omega) frame,Loop.startRead _ _ af (by omega) v.frame] at same
      have low (x : MachineState) : read x l.f < 2^32 := (x.getWord32 _).isLt
      rw [← BitVec.toNat_inj,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := low t; omega),
        Nat.mod_eq_of_lt (by have := low s; omega)] at same
      exact same
    have addr : (alignToDword (w q)).toNat = q-q%8 := by
      rw [alignToDword_toNat,small (by omega)]
    have away : alignToDword (w q) ≠ s.getReg .x4 := by
      intro same
      rw [same,v.frame,small (by omega)] at addr
      omega
    have align : l.start%8=0 := by cases l <;> decide
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
      PendingRead.insertion_keeps h out _ (by omega) away (by omega)]
  · have h1 := out.endEq
    have low : read t (l.f+4) < 2^32 := (t.getWord32 _).isLt
    rw [hi,Loop.endRead _ _ af (by omega) frame,w,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega

theorem inserted (v : Active l s ra n) (room : n < l.cap)
    (out : Matched.Inserted b s t a n l.modulus) :
    t.pc = loc b 141 ∧ Kept l s t ∧ Active l t ra (n+1) ∧ step l t = step l s := by
  obtain ⟨e,count⟩ := kept_insert v room out
  have state := out.field v.table.1 24 (by decide) (by decide)
  rw [v.frame] at state
  have eq : step l t = step l s := by
    cases l <;> exact congrArg (fun a => (extractWord32 a 0).toNat) state
  have ptr : cur l t = cur l s := by
    cases l <;> exact congrArg (fun a => (extractWord32 a 1).toNat) state
  exact ⟨by rw [out.pc,v.mode,Matched.destination]; rfl,e,
    v.update e count room (eq.symm ▸ v.data.bound) (by rw [eq,ptr]; exact v.data.cursor),eq⟩

#print axioms Active.table
#print axioms kept_insert
#print axioms inserted
end Alias29.U2752.HT3.Resume
