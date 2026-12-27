import KeygenEntry2752
/-!
# The keygen entry leaves every other register zero

`KeygenEntry2752.Invocation` lists x1, x2 and x10–x16 but has no field for the other registers
(`SignEntry2752.Invocation` has `other`). `Entry.other`: after the eight entry steps every register
outside `argRegs` = [x1, x2, x10, …, x16] is 0. The loader zeroes every register but x2, the seven
argument writes touch only x10–x16, and the JAL only x1. `Entry.run_other` packages it with
`Entry.run`.

The helpers `argWrite`, `argStep` and `decodedNext` restate the private `Arg.write`, `Arg.step`
and `Decoded.next` of `KeygenEntry2752`.
-/
namespace Alias29.U2752.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {kg sg vf : Image} {off : BitVec 21}

/-- The registers the entry block writes, and the stack pointer. -/
def argRegs : List Reg := [.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

def argWrite (a : Arg) (s : MachineState) : MachineState :=
  (s.setReg a.reg (Arg.value (s.getReg .x2) a)).setPC (s.pc + 4)

theorem argStep {s : MachineState} (a : Arg) (h : fetch kg s = some a.instruction) :
    Steps kg s 1 1 (argWrite a s) := by
  have hs : ordinaryStep s a.instruction = some (argWrite a s) := by
    cases a <;> simp [Arg.instruction, ordinaryStep, memoryArgumentsValid,
      memAccess, execInstrBr, argWrite, Arg.reg, Arg.value, signExtend12, MachineState.getReg]
  exact (Steps.step h hs (.refl _)).of_eq rfl (by cases a <;> rfl)

theorem decodedNext {pc : Word} {op : Instruction} {ops : List Instruction}
    (block : Decoded kg pc (op :: ops)) (s : MachineState) (atPc : s.pc = pc) :
    fetch kg s = some op ∧ Decoded kg (pc+4) ops := by
  obtain ⟨words, code, dec⟩ := block
  cases words with
  | nil => simp at dec
  | cons w ws =>
    obtain ⟨h, tail⟩ := List.cons.inj dec
    exact ⟨(code.fetch _ atPc).trans h, ws, code.tail, tail⟩

/-- Two step runs of the same length from one state end at the same state. -/
theorem steps_eq {im : Image} {s t t' : MachineState} {k c c' : Nat}
    (p : Steps im s k c t) (q : Steps im s k c' t') : t = t' := by
  have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((p.execute 0).symm.trans (q.execute 0))
  rw [show Riscv.execute im 0 t = pure _ from rfl, show Riscv.execute im 0 t' = pure _ from rfl,
    map_pure, map_pure] at e
  exact congrArg Execution.state e

theorem setup_other {args : List Arg} {pc : Word} {s : MachineState}
    (code : Decoded kg pc (operations args off)) (here : s.pc = pc)
    (zero : ∀ r, r ∉ argRegs → s.getReg r = 0) :
    ∃ t, Steps kg s args.length args.length t ∧ (∀ r, r ∉ argRegs → t.getReg r = 0) ∧
      fetch kg t = some (.base (.JAL .x1 off)) := by
  induction args generalizing s pc with
  | nil => exact ⟨s, .refl _, zero, (decodedNext code s here).1⟩
  | cons a xs ih =>
    obtain ⟨read, rest⟩ := decodedNext code s here
    have move : (argWrite a s).pc = pc + 4 := by change s.pc + 4 = _; rw [here]
    have z : ∀ r, r ∉ argRegs → (argWrite a s).getReg r = 0 := by
      intro r hr
      have ne : a.reg ≠ r := by
        rintro rfl; exact hr (by cases a <;> simp [argRegs, Arg.reg])
      rw [argWrite, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
      exact zero r hr
    obtain ⟨t, run, zt, jump⟩ := ih rest move z
    exact ⟨t, ((argStep a read).trans run).of_eq (by simp [Nat.add_comm]) (by simp [Nat.add_comm]),
      zt, jump⟩

/-- After the eight entry steps every register outside `argRegs` is zero. -/
theorem Entry.other (entry : Entry kg off) (size : kg.byteSize < MAX_PROGRAM_BYTES)
    (sk : SecretKey) {t : MachineState}
    (run : Steps kg (initialState (submission kg sg vf) .keygen sk) 8 8 t) :
    ∀ r, r ∉ argRegs → t.getReg r = 0 := by
  have init : Loaded .keygen kg sk (initialState (submission kg sg vf) .keygen sk) :=
    loaded (kg := kg) (sg := sg) (vf := vf) .keygen sk size
  obtain ⟨args, perm, block⟩ := entry
  obtain ⟨u, pre, zu, call⟩ := setup_other block init.pc
    (fun r hr => init.other r (by rintro rfl; exact hr (by simp [argRegs])))
  have len : args.length = 7 := perm.length_eq
  rw [len] at pre
  have last : Steps kg u 1 1 ((u.setReg .x1 (u.pc + 4)).setPC (u.pc + signExtend21 off)) :=
    .step call (by rfl) (.refl _)
  have same := steps_eq run (pre.trans last)
  subst same
  intro r hr
  have ne : Reg.x1 ≠ r := by rintro rfl; exact hr (by simp [argRegs])
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
  exact zu r hr

theorem Entry.run_other (entry : Entry kg off) (size : kg.byteSize < MAX_PROGRAM_BYTES)
    (sk : SecretKey) :
    ∃ t, Steps kg (initialState (submission kg sg vf) .keygen sk) 8 8 t ∧
      Invocation kg off sk (initialState (submission kg sg vf) .keygen sk) t ∧
      ∀ r, r ∉ argRegs → t.getReg r = 0 := by
  obtain ⟨t, run, inv⟩ := Entry.run (sg := sg) (vf := vf) entry size sk
  exact ⟨t, run, inv, entry.other size sk run⟩

#print axioms steps_eq
#print axioms Entry.other
#print axioms Entry.run_other
end Alias29.U2752.Keygen
