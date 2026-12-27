import HT3LaunchLazyEntry2752

/-! First match or exhaustion over an arbitrary lazy suffix. Every
label test is stated in the original memory and has an exact price. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {u y t : MachineState} {a : Draw} {k i : Nat}

structure Saved (u t : MachineState) (a : Draw) : Prop where
  frame : t.getReg .x4 = addr a.j
  mode : t.getReg .x7 = 0
  regs : RegsPreserved scratch u t
  keep : ∀ q, q ≠ addr a.j + 24 → t.getMem q = u.getMem q

structure Found (m : Mode) (u t : MachineState) (a : Draw) (i : Nat) : Prop extends Saved u t a where
  lt : i < a.remaining
  skipped : a.missed u i
  hit : a.equal u i
  pc : t.pc = loc (seek m) 99
  step : word t (addr a.j) 24 = BitVec.ofNat 64 a.step
  cur : word t (addr a.j) 28 = a.partner i + 32
  left : t.getReg .x17 = a.left i
  right : t.getReg .x18 = a.rhs i

structure Exhausted (m : Mode) (u t : MachineState) (a : Draw) : Prop extends Saved u t a where
  skipped : a.missed u a.remaining
  pc : t.pc = seek m
  step : word t (addr a.j) 24 = BitVec.ofNat 64 (a.step+1)
  cur : word t (addr a.j) 28 = 0

theorem AtScan.present (b : AtScan m u y a) (l : Layout u a) (hi : i < a.remaining) :
    Present y i := by
  have ok := l.partner hi
  have idx : slot y i = a.partner i := by rw [slot,b.cursor]; rfl
  rw [Present,idx,b.last]
  refine ⟨?_,ok.2.2,(slot_span ok).hi⟩
  rw [BitVec.ult,decide_eq_true_eq,l.at_index hi.le,l.at_index le_rfl]
  omega

theorem AtScan.eq_label (b : AtScan m u y a) (i : Nat) :
    y.getReg .x21 = label y (slot y i) ↔ a.equal u i := by
  rw [b.key,slot,b.cursor,label,label,word,word,MachineState.getMem,MachineState.getMem,b.mem]
  rfl

theorem AtScan.skipped (b : AtScan m u y a) (l : Layout u a) (le : i ≤ a.remaining)
    (none : a.missed u i) : Skipped y i :=
  fun r hr => ⟨b.present l (lt_of_lt_of_le hr le),fun eq => none r hr ((b.eq_label r).mp eq)⟩

theorem AtScan.save {w : Word} (b : AtScan m u y a) (l : Layout u a) (out : Write y t w) :
    Saved u t a := by
  have regs : RegsPreserved scratch u t :=
    b.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨out.frame.trans b.frame,(regs _ (by decide)).trans l.mode,regs,?_⟩
  intro q ne
  exact (out.keep q (by rw [stateAddr,b.frame]; exact ne)).trans (congrFun b.mem q)

theorem Entry.found (e : Entry m u a k) (l : Layout u a)
    (hi : i < a.remaining) (no : a.missed u i) (eq : a.equal u i) :
    ∃ t, Steps m.image u (k+(4*i+9)) (k+(4*i+9)) t ∧ Found m u t a i := by
  obtain ⟨y,front,b⟩ := e.scan l
  obtain ⟨t,run,pc,out,left,right⟩ := TopSeek.found (seek_code m) b.pc
    (by rw [b.frame]; exact l.frames.1) (b.skipped l hi.le no) (b.present l hi)
    ((b.eq_label i).mpr eq)
  have idx : slot y i = a.partner i := by rw [slot,b.cursor]; rfl
  have stored := out.stored
  rw [stateAddr,b.frame,idx] at stored
  rw [b.bit,idx,b.draw] at left right
  refine ⟨t,front.trans run,b.save l out,hi,no,eq,pc,?_,?_,?_,?_⟩
  · change (extractWord32 (t.getMem (addr a.j+24)) 0).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,b.mem]
    exact l.step
  · change (extractWord32 (t.getMem (addr a.j+24)) 1).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]
    have bound := (l.partner hi).2.1
    have a32 : (32 : Word).toNat = 32 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth]
    rw [BitVec.toNat_add_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [left,Draw.bit,Draw.left]; cases a.right <;> rfl
  · rw [right,Draw.bit,Draw.rhs]; cases a.right <;> rfl

theorem Entry.exhausted (e : Entry m u a k) (l : Layout u a)
    (no : a.missed u a.remaining) :
    ∃ t, Steps m.image u (k+(4*a.remaining+5)) (k+(4*a.remaining+5)) t ∧ Exhausted m u t a := by
  obtain ⟨y,front,b⟩ := e.scan l
  obtain ⟨t,run,pc,out,_⟩ := exhausted_range (seek_code m) b.pc
    (by rw [b.frame]; exact l.frames.1) (b.skipped l le_rfl no)
    (by rw [slot,b.cursor,b.last,Draw.partner]; simp [BitVec.ult])
  have stored := out.stored
  rw [incWord,stateAddr,b.frame,b.step] at stored
  refine ⟨t,front.trans run,b.save l out,no,pc,?_,?_⟩
  · change (extractWord32 (t.getMem (addr a.j+24)) 0).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1,BitVec.ofNat_add]
    have lt := l.size
    have one : (1 : Word).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · change (extractWord32 (t.getMem (addr a.j+24)) 1).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl

#print axioms AtScan.present
#print axioms AtScan.eq_label
#print axioms AtScan.skipped
#print axioms AtScan.save
#print axioms Entry.found
#print axioms Entry.exhausted
end Alias29.U2752.HT3.Launch.Group.Lazy
