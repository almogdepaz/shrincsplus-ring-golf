import HT3KeygenChain
import HT3CoeffTable

/-! Execute one HT3 leaf of the actual keygen image and identify
the three nodes copied to the record array at dispatch. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark
open Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)
open Signer.HT3Coeff (Table)

variable {s : MachineState} {g j X : Nat}

/-- From the coefficient table to the three exported endpoints.
The table is read at the first instruction of this leaf. -/
theorem leaf (entry : LeafAll.Entry .keygen s g j) (hj : j < LeafMark.size g)
    (table : Table s g X) (h : Hash) :
    ∃ t, Runs .keygen h s t (leafSteps .keygen g j) (leafCycles .keygen g j) 923 ∧
      LeafAll.Outcome .keygen h s t g j ∧ Triple t (12*g+j) (Top.triple (value h g j X)) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u,setup,pc,digit,ends,ptr,regs,mem⟩ := leaf_start .keygen entry.pc entry.leaf
  have first : AtChain .keygen u (12*g+j) (digits g) 0 :=
    ⟨pc,⟨(regs _ (by decide)).trans entry.ports.mode,(regs _ (by decide)).trans entry.ports.input,
      (regs _ (by decide)).trans entry.ports.len,(regs _ (by decide)).trans entry.ports.output,
      (regs _ (by decide)).trans entry.ports.radix⟩,
      (regs _ (by decide)).trans entry.top,ends,digit,ptr⟩
  have inp : Inputs u (12*g+j) (digits g) X := by
    refine ⟨hf,(digit_range g).2,(regs _ (by decide)).trans entry.leaf,?_,
      (mem _).trans table.tree,?_⟩
    · rw [regs _ (by decide),entry.offset,show (12*g+j)%12 = j by unfold LeafMark.size at hj; omega]
    · intro i hi
      rw [← table.coeff i hi,LeafPoly.words,LeafPoly.words,mem,mem,mem]
  obtain ⟨v,loops,path,exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  have tail := chains (count := 22) (es := []) path rfl inp ⟨rfl,by simp⟩
  dsimp only at tail
  rw [List.nil_append] at tail
  have values : Ends v 22 (Top.endpoints (value h g j X)) := by
    unfold value Top.leafMarks
    exact tail
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  obtain ⟨t,finish,out⟩ := dispatch (m := .keygen) exit.pc exit.ends hj
    ((kept _ (by decide)).trans entry.dst) ((kept _ (by decide)).trans entry.leaf)
    ((kept _ (by decide)).trans entry.count) ((kept _ (by decide)).trans entry.offset)
  have runs : Runs .keygen h s t (leafSteps .keygen g j) (leafCycles .keygen g j) 923 :=
    LeafAll.join (LeafAll.join (LeafAll.steps setup) loops) (LeafAll.steps finish)
  obtain ⟨w,trace,actual⟩ := LeafAll.run entry hj h
  have eq : w = t := by
    have e := (trace 0).symm.trans (runs 0)
    exact congrArg Execution.state e
  subst w
  exact ⟨t,runs,actual,exported (lf := value h g j X) out.output values⟩

#print axioms leaf
end Alias29.U2752.Keygen.HT3Triple
