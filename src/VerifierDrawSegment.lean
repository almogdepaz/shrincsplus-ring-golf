import VerifierDrawPass

/-! The path record table survives both the draw and the save at 4400.
Compose the live registers and memory frame all the way from the first
repeating path reader to the actual split decoder. -/
namespace Alias29.U2752.Verifier.DrawEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open Uniform2752.CountScreen.Draw (read decode)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
open OracleComp

variable {s t v : MachineState} {a : Accepted} {l : Fin 4} {p : Pair}
  {k : Fin 4} {sig : Wire.Sig2752 k} {i j : Fin 36} {n : Nat}

theorem loaded (f : LayerDraw.Frame v t l) (tab : Parent.Loaded v sig) :
    Parent.Loaded t sig := by
  intro j
  have same (q : Word) (lo : 4400 < q.toNat) : t.getMem q = v.getMem q :=
    f.outside q (by omega) (by intro eq; rw [eq] at lo; contradiction)
  have slot : 20480 ≤ (Combine.slot 0x5000 j.val).toNat ∧
      (Combine.slot 0x5000 j.val).toNat < 21632 := by
    simp only [Combine.slot,BitVec.toNat_ofNat]
    omega
  have other (q : Word) (small : q.toNat ≤ 24) :
      t.getMem (Combine.slot 0x5000 j.val + q) = v.getMem (Combine.slot 0x5000 j.val + q) := by
    apply same
    rw [BitVec.toNat_add]
    omega
  rw [Combine.record,same _ (by omega),other 8 (by decide),other 16 (by decide),
    other 24 (by decide)]
  exact tab j

def clobber := (Parent.changed ++ Order.updates) ++ LayerDraw.clobber

structure Saved (s t : MachineState) (sig : Wire.Sig2752 k) (j : Fin 36) : Prop where
  cursor : t.getMem 4400 = Combine.slot 0x5000 (j.val + 1)
  live : t.getReg .x24 = Combine.slot 0x5000 (j.val + 1)
  tab : Parent.Loaded t sig
  regs : RegsPreserved clobber s t
  mem : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → q ≠ 4400 → t.getMem q = s.getMem q

theorem save (out : Parent.Drawn s sig i n j l.val v) (f : LayerDraw.Frame v t l)
    (regs : RegsPreserved LayerDraw.clobber v t) : Saved s t sig j := by
  obtain ⟨_,_,_,ptr,tab,before,mem⟩ := out.frame
  exact ⟨f.saved.trans ptr,(regs .x24 (by decide)).trans ptr,loaded f tab,
    before.trans regs (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun q h ne => (f.outside q h ne).trans (mem q h)⟩

/-- The existential reply is for the budget, which must cover every
answer. `gate` below identifies it for any fixed answer function. -/
def AtDecoder (s : MachineState) (sig : Wire.Sig2752 k) (i : Fin 36) (n : Nat) (j : Fin 36)
    (a : Accepted) (l : Fin 4) (t : MachineState) : Prop :=
  ∃ w v ans d, Parent.Complete s w sig i n ∧
    Decoder v t a l (children w sig j) ans d ∧ Saved s t sig j

theorem segment (data : Data s a) (out : Parent.Drawn s sig i n j l.val v) :
    Segment image (AtDecoder s sig i n j a l) v 1 69 := by
  obtain ⟨w,c,e,_,_⟩ := bridge data out
  apply e.segment
  intro ans t g regs ok
  obtain ⟨d,dec⟩ := Option.ne_none_iff_exists'.mp ok
  exact ⟨w,v,ans,d,c,e.pass g regs dec,save out g.toFrame regs⟩

/-- Exact gate evaluation from PC 8188 given the path exit. The pair
at the request is expressed in the state before the last path record. -/
theorem gate (data : Data s a) (out : Parent.Drawn s sig i n j l.val v) (h : Hash) :
    ∃ w t, Parent.Complete s w sig i n ∧ Entry v a l (children w sig j) ∧ Saved s t sig j ∧
      let ans := h (request a l (children w sig j))
      let x := read ans
      LayerDraw.Gate v t l x ∧
      (∀ d, decode l.val x = some d → Decoder v t a l (children w sig j) ans d) ∧
      (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + LayerDraw.instructions l x) v) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (LayerDraw.cycles l x) 1) := by
  obtain ⟨w,c,e,_,_⟩ := bridge data out
  obtain ⟨t,g,regs,run⟩ := e.draw.gate h
  rw [e.query] at g run
  exact ⟨w,t,c,e,save out g.toFrame regs,g,fun _ dec => e.pass g regs dec,run⟩

theorem Entry.reject (e : Entry v a l p) (h : Hash)
    (bad : decode l.val (read (h (request a l p))) = none) :
    let x := read (h (request a l p))
    ∃ z : MachineState, z.pc = 8416 ∧ z.getReg .x10 = 1 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (LayerDraw.instructions l x + 3)) v) =
        ⟨.failure,z,LayerDraw.cycles l x + 3,1⟩ := by
  rw [← e.query] at bad ⊢
  exact e.draw.halt h bad

#print axioms save
#print axioms segment
#print axioms gate
#print axioms Entry.reject
end Alias29.U2752.Verifier.DrawEntry
