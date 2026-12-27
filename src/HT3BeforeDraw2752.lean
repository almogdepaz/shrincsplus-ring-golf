import HT3BeforeTransfer2752
import TopSeekRows

/-! Check the two read-only ways past seek on frame 2. If the lazy
list is shorter than its limit, CUR must be empty and STEP must have
reached the sum of the two completed child lengths. The test below
uses the machine's width and shift, in either draw order. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
open TopSeek (field)

variable {z : Counts} {n : Nat}

def total (s : MachineState) : Word :=
  ((w (read s 0x9212c) - w (read s 0x92100)) +
    (w (read s 0x9216c) - w (read s 0x92140))) >>> (5 : Nat)

def Closed (s : MachineState) (z : Counts) :=
  z.k = 7183 ∨ (read s 0x9209c = 0 ∧ (total s).toNat ≤ (w (read s 0x92098)).toNat)

theorem Outside.closed (h : Outside s t) (a : Closed s z) : Closed t z := by
  have keep (q : Nat) (ok : 0x2060 ≤ q ∧ q%4=0 ∧ q < 0x92200 ∧
      q ≠ 0x920c4 ∧ q ≠ 0x920ec ∧ q ≠ 0x920f4) : read t q = read s q :=
    h _ ok.1 ok.2.1 (by omega) ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2 (by omega)
  unfold Closed total at *
  rw [keep 0x9209c (by decide),keep 0x9212c (by decide),keep 0x92100 (by decide),
    keep 0x9216c (by decide),keep 0x92140 (by decide),keep 0x92098 (by decide)]
  exact a

theorem keptOutside (e : TopSeek.Kept s t) : Outside s t :=
  fun q _ _ _ _ _ _ _ => read_congr e.mem q

theorem AtTwo.move (a : AtTwo s ra z n) (e : TopSeek.Kept s t)
    (frame : t.getReg .x4 = s.getReg .x4) : AtTwo t ra z n := by
  have mem := keptOutside e
  have regs : ∀ r ∈ stable, r ∉ TopSeek.scratch := by decide
  refine ⟨a.control.move (fun r hr => e.regs r (regs r hr)) mem.link,
    mem.headers a.headers,mem.pending a.pending,frame.trans a.frame,
    (e.regs _ (by decide)).trans a.mode,(read_congr e.mem _).trans a.used,
    ⟨a.right.align,a.right.bound,?_⟩,a.size⟩
  intro i lt
  rw [read_congr e.mem]
  exact a.right.slots i lt

theorem AtTwo.word (a : AtTwo s ra z n) (off : Nat) :
    field s off = w (read s (0x92080+off)) := by
  rw [field,a.frame]
  exact Loop.field _ 0x92080 (by decide) (by decide) _

theorem AtTwo.children (a : AtTwo s ra z n) (e : TopSeek.Children s t) :
    (t.getReg .x8 = 0x92100 ∧ t.getReg .x9 = 0x92140) ∨
    (t.getReg .x8 = 0x92140 ∧ t.getReg .x9 = 0x92100) := by
  have kids : field s 16 = 0x92100 := (a.word 16).trans (congrArg w a.headers.kids2)
  have bit : (field s 24 &&& (1 : Word)) = BitVec.setWidth 64 (BitVec.ofBool ((field s 24).getLsbD 0)) :=
    BitVec.and_one_eq_setWidth_ofBool_getLsbD
  rw [e.partner,e.drawn,TopSeek.other,TopSeek.draw,kids,TopSeek.offset,TopSeek.side,bit]
  cases (field s 24).getLsbD 0 <;> decide

theorem AtTwo.draw (a : AtTwo s ra z n) (e : TopSeek.Children s t)
    (bound : (total s).toNat ≤ (w (read s 0x92098)).toNat) :
    TopSeek.Span (t.getReg .x8) 64 ∧ TopSeek.Span (t.getReg .x9) 64 ∧ TopSeek.done t = true := by
  have sum : TopSeek.total t = total s := by
    have assoc (x y z : Word) : x + y - z = x + (y - z) := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have left (off : Nat) : TopSeek.word t 0x92100 off = w (read s (0x92100+off)) :=
      (Loop.field t 0x92100 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    have right (off : Nat) : TopSeek.word t 0x92140 off = w (read s (0x92140+off)) :=
      (Loop.field t 0x92140 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    unfold TopSeek.total TopSeek.complete TopSeek.startAt total
    rw [TopSeek.first_eq,TopSeek.first_eq]
    rcases a.children e with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,left 44,left 0,right 44,right 0,assoc]
    · rw [x,y,left 44,left 0,right 44,right 0,assoc,BitVec.add_comm]
  have done : TopSeek.done t = true := by
    rw [TopSeek.done,sum,e.step,a.word,BitVec.ult,decide_eq_false (Nat.not_lt.mpr bound)]
    rfl
  rcases a.children e with ⟨x,y⟩|⟨x,y⟩ <;>
    exact ⟨by rw [x]; unfold TopSeek.Span; decide,by rw [y]; unfold TopSeek.Span; decide,done⟩

#print axioms AtTwo.move
#print axioms AtTwo.draw
end Alias29.U2752.HT3.Before
