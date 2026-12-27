import VerifierExtractStore
import VerifierDivide2752

/-! At PC 5936 for a second time. The first guard record has been
decoded and the active limb span now contains the quotient by 135. -/
namespace Alias29.U2752.Verifier.Extract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun OracleComp
open Uniform2752.Digest (Accepted good)
open FirstDivide (AtExtract dividend nextIndex instructions cycles)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

variable {s u w t : MachineState} {input : ShrincsGolf.Input size .verify}

/-- State after the first fixed field. The live input may be malformed. -/
structure Guard (w t : MachineState) (input : ShrincsGolf.Input size .verify) : Prop where
  pc : t.pc = 5936
  record : Combine.record t 0x2000 = decoded input.2.2 135 92 121 1
  modulus : t.getMem 0x2018 = 0
  descriptor : t.getReg .x12 = FirstDivide.ptr + 32
  output : t.getReg .x13 = 0x2020
  limit : t.getReg .x14 = 0x2000 + 143*32
  active : FirstDivide.Active t (nextIndex 50 (dividend input / 135)) (dividend input / 135)
  zero : t.getReg .x26 = 0 ↔ dividend input / 135 = 0
  inputs : readInputs .verify t = input
  frame : ∀ p : Word, p.toNat < 0x2000 ∨ 0x2020 ≤ p.toNat → t.getMem p = w.getMem p

theorem Guard.packed (g : Guard w t input) {k : Fin 4} (sig : Wire.Sig2752 k)
    (h : input.2.2 = Wire.pack sig) : Combine.record t 0x2000 = sig.guard.val := by
  rw [g.record, h]
  exact Wire.image_read_fixed k sig ⟨0, by decide⟩

theorem first (a : AtExtract s u w input) :
    ∃ t, Steps image w 36 36 t ∧ Guard w t input := by
  have ready : Ready w input.2.2 135 92 121 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> rw [a.pointer] <;> decide
    · rw [← a.inputs]; rfl
    · rw [aW, a.pointer]; exact congrArg BitVec.toNat a.desc.low
    · rw [a.pointer]; exact congrArg BitVec.toNat a.desc.width
    · rw [a.digit, dividend, Nat.div_one]
      rfl
  obtain ⟨t, step, post, back⟩ :=
    fixed_step ⟨0, by decide⟩ a.divided.pc ready (by decide) a.out a.limit
  have frame (p : Word) (hp : p.toNat < 0x2000 ∨ 0x2020 ≤ p.toNat) :
      t.getMem p = w.getMem p := post.frame p (by rw [a.out]; exact hp)
  refine ⟨t, step, back, ?_, ?_, ?_, ?_, (post.regs _ (by decide)).trans a.limit,
    post.active (by rw [a.out]; decide) a.divided.active, ?_, ?_, frame⟩
  · exact a.out ▸ post.record
  · have eq := post.modulus
    rw [a.out, a.pointer] at eq
    exact eq.trans a.desc.modulus
  · rw [post.descriptor, a.pointer]
  · rw [post.output, a.out]; rfl
  · rw [post.regs _ (by decide), a.divided.zero]
  · exact VerifyDigest.retain a.inputs (fun p _ hi => frame p (by omega))

/-- The digest test is the only precondition. All pointers, access
conditions, descriptor words and data are obtained from the loader.
The witness at the earlier ring exit remains available to the caller. -/
theorem fromInput (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    let k := Locate.count (Locate.indexOf a.val)
    let q := dividend input / 135
    ∃ s v u w t, RingDigits.AtUnpack s v a ∧ AtExtract v u w input ∧ Guard w t input ∧
      RankFront.Loaded t ∧
      (∀ p : Word, base ≤ p.toNat → t.getMem p = z.getMem p) ∧
      ∀ fuel, evalWithAnswerFn h
        (Riscv.execute image (fuel + (1416 + k + instructions 50 q)) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (1704 + k + cycles 50 q) 1 := by
  obtain ⟨s, v, u, w, ring, divide, bank, data, start⟩ := FirstDivide.fromInput kg sg input h g
  obtain ⟨t, run, out⟩ := first divide
  refine ⟨s, v, u, w, t, ring, divide, out, bank.keep ?_, ?_, ?_⟩
  · intro p lo _
    unfold RankFront.start at lo
    exact out.frame p (by omega)
  · intro p hi
    exact (out.frame p (by unfold base at hi; omega)).trans (data p hi)
  · intro fuel
    let k := Locate.count (Locate.indexOf (Locate.answer h input))
    let q := dividend input / 135
    have eq := start (fuel+36)
    rw [run.execute, evalWithAnswerFn_map, charge_charge] at eq
    rw [show fuel+36+(1380+k+instructions 50 q) = fuel+(1416+k+instructions 50 q) by omega,
        show 1668+k+cycles 50 q+36 = 1704+k+cycles 50 q by omega] at eq
    exact eq

#print axioms Guard.packed
#print axioms first
#print axioms fromInput
end Alias29.U2752.Verifier.Extract
