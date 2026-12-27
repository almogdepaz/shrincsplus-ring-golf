import SignLoadSites2752
/-!
# x3 holds the link page `0xb2000` on the tree range `[0x581c, 0x5e04)` of the sign image

Gap (2) of the referee's read of the SignerVisit note §2.2: the loads through x3 on
`[0x5818, 0x5e04)` (`0x5834`: `8(x3)`, `0x5dfc`: `0(x3)`) need x3 = `0xb2000`.

Generic step facts, for any image:
* `dest`, `succ`: the register an instruction may write, and its possible next PCs (none listed
  for JALR).
* `reg_frame`: an ordinary step leaves every register other than `dest` unchanged.
* `pc_succ`: an ordinary step that is not a JALR moves to a PC in `succ`.
* `writeHash_reg`, `writeHash_pc`: a HASH step keeps every register and advances by 4.

For the sign image:
* `tree_ok` (`decide +kernel` over S): every instruction at `[0x581c, 0x5e00)` decodes, does not
  write x3, is not a JALR, and has all successors in `[0x581c, 0x5e04)`. `exit_at`: `0x5e00` is
  `jalr x0, 0(x1)`. `entry_at`: `0x5818` is `lui x3, 0xb2`.
* `tree_step`: from a PC in `[0x581c, 0x5e00)` with x3 = `0xb2000`, an ordinary step or a HASH
  step reaches a PC in `[0x581c, 0x5e04)` with x3 = `0xb2000`. `tree_entry`: the step at `0x5818`
  reaches `0x581c` with x3 = `0xb2000`. So x3 = `0xb2000` at every visit of `[0x581c, 0x5e04)` in a
  run segment that enters the range from `0x5818`. The only way out is the return at `0x5e00`.
* `link_loads`: with x3 = `0xb2000`, the loads at `0x5834` and `0x5dfc` read `0xb2008` and
  `0xb2000`.
-/
namespace Alias29.U2752.Signer.LoadSites
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 100000

/-- The register a base instruction may write. -/
def rdOf : Instr → Option Reg
  | .ADD rd _ _ | .SUB rd _ _ | .SLL rd _ _ | .SRL rd _ _ | .SRA rd _ _ | .AND rd _ _
  | .OR rd _ _ | .XOR rd _ _ | .SLT rd _ _ | .SLTU rd _ _ => some rd
  | .ADDI rd _ _ | .ANDI rd _ _ | .ORI rd _ _ | .XORI rd _ _ | .SLTI rd _ _ | .SLTIU rd _ _
  | .LD rd _ _ | .LW rd _ _ | .LWU rd _ _ | .LB rd _ _ | .LH rd _ _ | .LBU rd _ _ | .LHU rd _ _
  | .JALR rd _ _ | .ADDIW rd _ _ => some rd
  | .SLLI rd _ _ | .SRLI rd _ _ | .SRAI rd _ _ | .SLLIW rd _ _ | .SRLIW rd _ _ => some rd
  | .LUI rd _ | .AUIPC rd _ | .JAL rd _ | .MV rd _ | .LI rd _ => some rd
  | .SUBW rd _ _ | .SRLW rd _ _ | .MUL rd _ _ | .MULH rd _ _ | .MULHSU rd _ _ | .MULHU rd _ _
  | .DIV rd _ _ | .DIVU rd _ _ | .REM rd _ _ | .REMU rd _ _ => some rd
  | _ => none

def dest : Instruction → Option Reg
  | .base i => rdOf i
  | .word _ rd _ _ => some rd
  | .sraiw rd _ _ => some rd

def isJalr : Instruction → Bool
  | .base (.JALR ..) => true
  | _ => false

def succ (pc : Word) : Instruction → List Word
  | .base (.BEQ _ _ o) | .base (.BNE _ _ o) | .base (.BLT _ _ o) | .base (.BGE _ _ o)
  | .base (.BLTU _ _ o) | .base (.BGEU _ _ o) => [pc + 4, pc + signExtend13 o]
  | .base (.JAL _ o) => [pc + signExtend21 o]
  | .base (.JALR ..) => []
  | _ => [pc + 4]

@[simp] theorem getReg_setMem' (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

theorem reg_frame {s t : MachineState} {op : Instruction} (h : ordinaryStep s op = some t)
    (r : Reg) (hr : dest op ≠ some r) : t.getReg r = s.getReg r := by
  cases op with
  | base i =>
    cases i <;> simp only [ordinaryStep, Option.ite_none_right_eq_some, Option.some.injEq,
      reduceCtorEq] at h <;> (try obtain ⟨_, h⟩ := h) <;> subst h <;>
      simp only [dest, rdOf, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true] at hr <;>
      simp only [execInstrBr] <;> (try split) <;>
      simp [MachineState.setByte, MachineState.setHalfword, MachineState.setWord32,
        MachineState.getReg_setReg_ne, *]
  | word o rd a b =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst h
    simp only [dest, ne_eq, Option.some.injEq] at hr
    simp [MachineState.getReg_setReg_ne, hr]
  | sraiw rd a b =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst h
    simp only [dest, ne_eq, Option.some.injEq] at hr
    simp [MachineState.getReg_setReg_ne, hr]

theorem pc_succ {s t : MachineState} {op : Instruction} (h : ordinaryStep s op = some t)
    (hj : isJalr op = false) : t.pc ∈ succ s.pc op := by
  cases op with
  | base i =>
    cases i <;> simp only [ordinaryStep, Option.ite_none_right_eq_some, Option.some.injEq,
      reduceCtorEq] at h <;> (try obtain ⟨_, h⟩ := h) <;> subst h <;>
      simp only [isJalr, reduceCtorEq] at hj <;>
      simp only [execInstrBr, succ] <;> (try split) <;> simp
  | word o rd a b =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst h; simp [succ]
  | sraiw rd a b =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst h; simp [succ]

theorem writeHash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := by
  rw [writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords]

theorem writeHash_pc (s : MachineState) (a : BitVec 256) : (writeHash s a).pc = s.pc + 4 := rfl

/-! ### The sign image on the tree range -/

def treeOK (k : Nat) : Bool :=
  match S[k]? with
  | some w =>
    match decodeInstruction w with
    | some op => (dest op != some .x3) && !isJalr op &&
        (succ (BitVec.ofNat 64 (0x5808 + 4*k)) op).all
          fun q => decide (0x581c ≤ q.toNat) && decide (q.toNat < 0x5e04)
    | none => false
  | none => false

theorem tree_all : (List.range 382).all (fun k => decide (k < 5) || treeOK k) = true := by
  decide +kernel

theorem tree_ok (k : Nat) (lo : 5 ≤ k) (hi : k < 382) : treeOK k = true := by
  have := List.all_eq_true.mp tree_all k (List.mem_range.mpr hi)
  simpa [show ¬ k < 5 by omega] using this

/-- The decoded instruction at a PC of S. -/
theorem fetch_S {s : MachineState} {op : Instruction} (lo : 0x5808 ≤ s.pc.toNat)
    (hi : s.pc.toNat < 0x621c) (f : fetch image s = some op) :
    s.pc.toNat % 4 = 0 ∧ ∃ w, S[(s.pc.toNat - 0x5808) / 4]? = some w ∧
      decodeInstruction w = some op := by
  unfold fetch at f
  split at f
  · rename_i al
    refine ⟨al.2, ?_⟩
    have k_lt : (s.pc.toNat - 0x5808) / 4 < 645 := by omega
    have idx : (s.pc.toNat - 0x1000) / 4 = 0x1202 + (s.pc.toNat - 0x5808) / 4 := by omega
    rw [idx, ← S_get _ k_lt] at f
    revert f
    cases S[(s.pc.toNat - 0x5808) / 4]? with
    | none => intro f; cases f
    | some w => intro f; exact ⟨w, rfl, f⟩
  · cases f

def InTree (s : MachineState) : Prop := 0x581c ≤ s.pc.toNat ∧ s.pc.toNat < 0x5e04

theorem tree_step {s : MachineState} {op : Instruction} (lo : 0x581c ≤ s.pc.toNat)
    (hi : s.pc.toNat < 0x5e00) (h3 : s.getReg .x3 = 0xb2000) (f : fetch image s = some op) :
    (∀ t, ordinaryStep s op = some t → InTree t ∧ t.getReg .x3 = 0xb2000) ∧
    (op = .base .ECALL → ∀ a, InTree (writeHash s a) ∧ (writeHash s a).getReg .x3 = 0xb2000) := by
  obtain ⟨al, w, hw, dec⟩ := fetch_S (by omega) (by omega) f
  have ok := tree_ok ((s.pc.toNat - 0x5808) / 4) (by omega) (by omega)
  have pc_eq : BitVec.ofNat 64 (0x5808 + 4 * ((s.pc.toNat - 0x5808) / 4)) = s.pc := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  unfold treeOK at ok
  rw [hw] at ok
  simp only [dec, pc_eq, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨nd, nj⟩, sc⟩ := ok
  refine ⟨fun t st => ?_, fun e a => ?_⟩
  · exact ⟨sc _ (pc_succ st nj), (reg_frame st .x3 nd).trans h3⟩
  · subst e
    refine ⟨?_, (writeHash_reg s a .x3).trans h3⟩
    have := sc (s.pc + 4) (by simp [succ])
    rw [InTree, writeHash_pc]
    exact this

theorem entry_at {s : MachineState} (pc : s.pc = 0x5818) :
    fetch image s = some (.base (.LUI .x3 0xb2)) := by
  have al : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := by rw [pc]; decide
  unfold fetch
  rw [if_pos al, show (s.pc.toNat - 0x1000) / 4 = 0x1202 + 4 by rw [pc]; rfl, ← S_get 4 (by decide)]
  rfl

theorem tree_entry {s t : MachineState} (pc : s.pc = 0x5818)
    (st : ordinaryStep s (.base (.LUI .x3 0xb2)) = some t) :
    InTree t ∧ t.getReg .x3 = 0xb2000 := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true, Option.some.injEq] at st
  subst st
  refine ⟨?_, ?_⟩
  · simp only [InTree, execInstrBr, MachineState.setPC, pc]
    decide
  · simp only [execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    decide

theorem exit_at {s : MachineState} (pc : s.pc = 0x5e00) :
    fetch image s = some (.base (.JALR .x0 .x1 0)) := by
  have al : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := by rw [pc]; decide
  unfold fetch
  rw [if_pos al, show (s.pc.toNat - 0x1000) / 4 = 0x1202 + 382 by rw [pc]; rfl,
    ← S_get 382 (by decide)]
  rfl

/-- The two x3 loads on the range, at the link page. -/
theorem link_loads {s : MachineState} {i : Instr} (h3 : s.getReg .x3 = 0xb2000)
    (lo : 0x5818 ≤ s.pc.toNat) (hi : s.pc.toNat < 0x5e04) (f : fetch image s = some (.base i))
    (m : isMem i = true) (base : (access i).map (·.1) = some .x3) :
    memAccess s i = some (0xb2008, 8, false) ∨ memAccess s i = some (0xb2000, 8, false) ∨
      (access i).map (·.2.2.2) = some true := by
  have site := site_of_fetch (by omega) (by omega) f m
  rw [access_eq]
  have hall : ∀ e ∈ sites, 0x5818 ≤ e.1 → e.1 < 0x5e04 → (access e.2).map (·.1) = some .x3 →
      access e.2 = some (.x3, 8, 8, false) ∨ access e.2 = some (.x3, 0, 8, false) ∨
        (access e.2).map (·.2.2.2) = some true := by
    decide +kernel
  rcases hall _ site lo hi base with e | e | e
  · left; rw [e]; simp [h3]; decide
  · right; left; rw [e]; simp [h3]; decide
  · right; right; exact e

#print axioms reg_frame
#print axioms pc_succ
#print axioms tree_ok
#print axioms tree_step
#print axioms tree_entry
#print axioms exit_at
#print axioms link_loads
end Alias29.U2752.Signer.LoadSites
