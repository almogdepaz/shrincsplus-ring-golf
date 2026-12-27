import HT3MarksExport
import HT3DiscloseRun

/-! One complete HT3 signer leaf from its loaded coefficients through
the dispatch, with the exact bank used by HT3 disclosure. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)

variable {s t u : MachineState} {g j X r : Nat} {h : Hash}

def value (h : Hash) (g j X : Nat) : Top.Leaf :=
  evalWithAnswerFn h (Top.leafMarks (12*g+j) (coefsOf (digits g) X))

structure Built (h : Hash) (s t : MachineState) (g j X : Nat) : Prop where
  runs : Runs .sign h s t (leafSteps .sign g j) (leafCycles .sign g j) 923
  actual : LeafAll.Outcome .sign h s t g j
  retained : Retained.Range h s t (945*(12*g+j)) (945*(12*g+j+1)) (leafSteps .sign g j)
  bank : HT3Disclose.Loaded t (12*g+j) (value h g j X)
  triple : Triple t (12*g+j) (Top.triple (value h g j X))

/-- Includes the 10-instruction leaf entry, Horner evaluations for all
22 chains, 923 one-block rounds and the three-endpoint export. -/
theorem run (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) : ∃ t, Built h s t g j X := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u,setup,pc,digit,ends,ptr,regs,mem⟩ := leaf_start .sign entry.pc entry.leaf
  have first : AtChain .sign u (12*g+j) (digits g) 0 :=
    ⟨pc,⟨(regs _ (by decide)).trans entry.ports.mode,(regs _ (by decide)).trans entry.ports.input,
      (regs _ (by decide)).trans entry.ports.len,(regs _ (by decide)).trans entry.ports.output,
      (regs _ (by decide)).trans entry.ports.radix⟩,
      (regs _ (by decide)).trans entry.top,ends,digit,ptr⟩
  have inp : Inputs u (12*g+j) (digits g) X := by
    refine ⟨hf,(digit_range g).2,(regs _ (by decide)).trans entry.leaf,?_,
      (mem _).trans tree,?_⟩
    · rw [regs _ (by decide),entry.offset,show (12*g+j)%12 = j by unfold LeafMark.size at hj; omega]
    · intro i hi
      rw [← table i hi,LeafPoly.words,LeafPoly.words,mem,mem,mem]
  obtain ⟨v,loops,path,exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  obtain ⟨bank,values⟩ := leaf path inp
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  obtain ⟨t,finish,out⟩ := dispatch (m := .sign) exit.pc exit.ends hj
    ((kept _ (by decide)).trans entry.dst) ((kept _ (by decide)).trans entry.leaf)
    ((kept _ (by decide)).trans entry.count) ((kept _ (by decide)).trans entry.offset)
  have runs : Runs .sign h s t (leafSteps .sign g j) (leafCycles .sign g j) 923 :=
    LeafAll.join (LeafAll.join (LeafAll.steps setup) loops) (LeafAll.steps finish)
  obtain ⟨w,range,actual⟩ := Retained.leaf entry hj h
  have eq := range.trace.unique ⟨_,_,runs⟩
  subst w
  exact ⟨t,runs,actual,range,bank.keep hf (export_kept out.output hf),exported out.output values⟩

/-- Use just the 22 surviving selected slots to disclose this leaf.
No chain-value assumption is required at the earlier stores. -/
theorem Built.disclose (a : Built h s t g j X) (entry : HT3Disclose.Entry u)
    (pick : Retained.selectedLeaf u = 12*g+j) (kept : Retained.SelectionsKept t u)
    (out : UpperDecode.Output .three u r) (hr : r < Uniform2752.CountScreen.newNX 3) :
    ∃ v, HT3Disclose.Run u v (value h g j X) (HT3Disclose.digits r) := by
  have d := HT3Disclose.Decoded.of_output out hr
  have bank := a.bank
  rw [← pick] at bank
  exact HT3Disclose.run entry d (Top.leaf_shape _ _ _) (bank.selected kept d)

#print axioms run
#print axioms Built.disclose
end Alias29.U2752.Signer.HT3Marks
