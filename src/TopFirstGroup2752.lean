import TopCall2752
import TreeLeafPrf2752

/-! From the HT3 call to the first group of coefficients, with the
saved control words still available for the eventual return. -/
namespace Alias29.U2752.TopCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeLeaf (queries Coefficients Preserved)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private theorem control {s t : MachineState} (kept : Preserved s t 0) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 :=
  ⟨kept.frame _ (by decide) (by decide),kept.frame _ (by decide) (by decide)⟩

/-- From the actual keygen loader. No hypothesis about the initial
memory, key words, register file, PRF answers or saved link. -/
theorem keygen_first (sg vf : Image) (sk : SecretKey) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    SimRun Keygen.Image2752.image s (queries (sk.extractLsb' 128 128) 0) 130
      (fun t as k => Coefficients 5956 t 0 as ∧
        t.getMem 0xb2000 = 0x1020 ∧ t.getMem 0xb2008 = 0 ∧
        t.getReg .x1 = 0x1158 ∧ t.getReg .x2 = BitVec.ofNat 64 (dataBase Keygen.Image2752.image) ∧
        k = ⟨130,1813,13,13⟩) := by
  obtain ⟨u,v,run,inv,out,saved,tree,zero⟩ := keygen_leaves sg vf sk
  have group := TreeLeaf.keygen out.pc zero (out.seed inv.key)
  refine (SimRun.steps_then run group).conseq le_rfl ?_
  rintro t as k ⟨c,⟨coef,kept,rfl⟩,_,rfl⟩ _
  exact ⟨coef,(control kept).1.trans saved,(control kept).2.trans tree,
    kept.link.trans out.ra,kept.stack.trans ((out.regs _ (by decide)).trans inv.sp),rfl⟩

/-- The corresponding signer interval starts at the tree call itself.
The caller's link and stack pointer are arbitrary. -/
theorem signer_first {s : MachineState} {sk : SecretKey} (pc : s.pc = 0x5808)
    (zero : s.getReg .x11 = 0) (key : readBuffer s 0 32 = sk) :
    SimRun Signer.image s (queries (sk.extractLsb' 128 128) 0) 122
      (fun t as k => Coefficients 24068 t 0 as ∧
        t.getMem 0xb2000 = s.getReg .x1 ∧ t.getMem 0xb2008 = 0 ∧
        t.getReg .x1 = 0x5818 ∧ t.getReg .x2 = s.getReg .x2 ∧ k = ⟨122,1805,13,13⟩) := by
  obtain ⟨v,run,out⟩ := signer.call pc
  have group := TreeLeaf.signer out.pc ((out.regs _ (by decide)).trans zero) (out.seed key)
  refine (SimRun.steps_then run group).conseq le_rfl ?_
  rintro t as k ⟨c,⟨coef,kept,rfl⟩,_,rfl⟩ _
  exact ⟨coef,(control kept).1.trans out.saved,(control kept).2.trans (out.index.trans zero),
    kept.link.trans out.ra,kept.stack.trans (out.regs _ (by decide)),rfl⟩

#print axioms keygen_first
#print axioms signer_first
end Alias29.U2752.TopCall
