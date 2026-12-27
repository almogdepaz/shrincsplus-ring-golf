import HT3PendingLoop2752

/-! Machine data read by the pending passes on frames 3 and 4.
The pass can write the packet, END, STEP, CUR and active records.
All other aligned words above the packet and all call ports survive. -/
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

inductive Level | three | four

def Level.f : Level → Nat | .three => 0x920c0 | .four => 0x92100
def Level.kid : Level → Nat | .three => 0x92180 | .four => 0x92200
def Level.start : Level → Nat | .three => 0x13e438 | .four => 0x1bc870
def Level.cap : Level → Nat | .three => 7183 | .four => 1492
def Level.parent : Level → Nat | .three => 0x92040 | .four => 0x92080
def Level.modulus : Level → Nat | .three => 524288 | .four => 256

def step (l : Level) (s : MachineState) := read s (l.f+24)
def cur (l : Level) (s : MachineState) := read s (l.f+28)
def total (l : Level) (s : MachineState) : Word :=
  ((w (read s (l.kid+44)) - w (read s l.kid)) +
   (w (read s (l.kid+108)) - w (read s (l.kid+64)))) >>> (5 : Nat)

/-- The clipped end has space for the final increment even when
the two children have different residues modulo 32. -/
def Address (x : Nat) := 0x2060 ≤ x ∧ x%8 = 0 ∧ x ≤ 2^24
def Edge (x : Nat) := 0x2060 ≤ x ∧ x%8 = 0 ∧ x+32 ≤ 2^24

structure Arrays (l : Level) (s : MachineState) : Prop where
  first : Edge (read s l.kid)
  second : Edge (read s (l.kid+64))
  stop : Edge (read s (l.kid+44))
  last : Edge (read s (l.kid+108))
  length : (total l s).toNat ≤ 2984

structure Ready (l : Level) (s : MachineState) : Prop extends Arrays l s where
  bound : step l s ≤ 2984
  cursor : cur l s = 0 ∨ (step l s < 2984 ∧ Address (cur l s))

structure Header (l : Level) (s : MachineState) : Prop where
  start : read s l.f = l.start
  limit : read s (l.f+8) = l.start + 32*l.cap
  kids : read s (l.f+16) = l.kid
  parent : read s (l.f+20) = l.parent
  modulus : read s (l.parent+12) = l.modulus

structure Active (l : Level) (s : MachineState) (ra : Word) (n : Nat) : Prop where
  control : Before.Control s ra
  frame : s.getReg .x4 = w l.f
  mode : s.getReg .x7 = 1
  header : Header l s
  count : read s (l.f+4) = l.start + 32*n
  bound : n ≤ l.cap
  data : Ready l s

abbrev Away (l : Level) (q : Nat) :=
  0x2060 ≤ q ∧ q%4=0 ∧ q+4 ≤ 2^24 ∧ q ≠ l.f+4 ∧ q ≠ l.f+24 ∧ q ≠ l.f+28 ∧
    (q < l.start ∨ l.start+32*l.cap ≤ q)

structure Kept (l : Level) (s t : MachineState) : Prop where
  regs : ∀ r ∈ Before.stable, t.getReg r = s.getReg r
  frame : t.getReg .x4 = s.getReg .x4
  mode : t.getReg .x7 = s.getReg .x7
  link : t.getMem 0xb2000 = s.getMem 0xb2000
  mem : ∀ q, Away l q → read t q = read s q

variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

theorem Kept.trans (a : Kept l s t) (c : Kept l t u) : Kept l s u :=
  ⟨fun r h => (c.regs r h).trans (a.regs r h),c.frame.trans a.frame,c.mode.trans a.mode,
    c.link.trans a.link,fun q h => (c.mem q h).trans (a.mem q h)⟩

theorem Kept.of_seek (keep : TopSeek.Kept s t) (frame : t.getReg .x4 = s.getReg .x4) :
    Kept l s t := by
  have regs : ∀ r ∈ Before.stable, r ∉ TopSeek.scratch := by decide
  exact ⟨fun r hr => keep.regs r (regs r hr),frame,keep.regs _ (by decide),
    by rw [MachineState.getMem,MachineState.getMem,keep.mem],fun q _ => read_congr keep.mem q⟩

theorem Arrays.move (v : Arrays l s) (keep : ∀ q, Away l q → read t q = read s q) :
    Arrays l t := by
  have a := keep l.kid (by cases l <;> decide)
  have b := keep (l.kid+64) (by cases l <;> decide)
  have c := keep (l.kid+44) (by cases l <;> decide)
  have d := keep (l.kid+108) (by cases l <;> decide)
  exact ⟨a.symm ▸ v.first,b.symm ▸ v.second,c.symm ▸ v.stop,d.symm ▸ v.last,
    by rw [total,a,b,c,d]; exact v.length⟩

theorem Active.update (v : Active l s ra n) (e : Kept l s t)
    (count : read t (l.f+4) = l.start+32*i) (bound : i ≤ l.cap)
    (le : step l t ≤ 2984) (cursor : cur l t = 0 ∨ (step l t < 2984 ∧ Address (cur l t))) :
    Active l t ra i := by
  refine ⟨v.control.move e.regs e.link,e.frame.trans v.frame,e.mode.trans v.mode,
    ?_,count,bound,v.data.toArrays.move e.mem,le,cursor⟩
  have h := v.header
  cases h
  constructor <;> rw [e.mem _ (by cases l <;> decide)] <;> assumption

theorem Active.move (v : Active l s ra n) (e : TopSeek.Kept s t)
    (frame : t.getReg .x4 = s.getReg .x4) : Active l t ra n :=
  v.update (.of_seek e frame) ((read_congr e.mem _).trans v.count) v.bound
    (by rw [step,read_congr e.mem]; exact v.data.bound)
    (by rw [cur,step,read_congr e.mem,read_congr e.mem]; exact v.data.cursor)

theorem Active.word (v : Active l s ra n) (off : Nat) :
    TopSeek.field s off = w (read s (l.f+off)) := by
  rw [TopSeek.field,v.frame]
  exact Loop.field s l.f (by cases l <;> decide) (by cases l <;> decide) off

theorem Active.span (v : Active l s ra n) : TopSeek.Span (s.getReg .x4) 64 := by
  rw [v.frame]; cases l <;> unfold TopSeek.Span <;> decide

theorem Active.full (v : Active l s ra n) : TopSeek.full s = true ↔ n = l.cap := by
  have := v.bound
  have hi : l.start + 32*l.cap ≤ 2^24 := by cases l <;> decide
  rw [TopSeek.full,v.word,v.word,v.count,v.header.limit,BitVec.ult,small (by omega),
    small hi,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

#print axioms Arrays.move
#print axioms Active.update
#print axioms Active.full
end Alias29.U2752.HT3.Resume
