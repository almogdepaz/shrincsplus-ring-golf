import HT3MarksStart

/-! Join the actual 22-chain loop. Every chain stores its ideal marks
and extends the list of endpoints available to later absorbing steps. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open HT3Disclose (Stored stored_iff)
open Alias29.U2752.Top (Leaf endpoints)

variable {s t u v : MachineState} {f d n X count : Nat} {es : List Node}
  {h : Hash} {x : Node}

theorem Ends.extend_mode {m : Mode} (ends : Ends s d es) (q : LeafAll.Chain m h s u f n d t)
    (hd : d < 22) (last : End u d x) : Ends u (d+1) (es ++ [x]) := by
  have prior : Ends u d es := by
    apply ends.keep hd.le
    intro p lo hi
    exact q.keep hd p ⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩
      (.inl hi)
  refine ⟨by rw [List.length_append,prior.length]; rfl,?_⟩
  intro j hj
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : j < d
  · rw [List.getElem?_append_left (by rw [prior.length]; exact lt)]
    rw [← List.getD_eq_getElem?_getD]
    exact prior.get j lt
  · have : j = d := by omega
    subst j
    rw [List.getElem?_append_right (by rw [prior.length]), prior.length, Nat.sub_self]
    exact last

theorem Ends.extend (ends : Ends s d es) (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) (last : End u d x) : Ends u (d+1) (es ++ [x]) :=
  Ends.extend_mode ends q hd last

/-- All the marks for the remaining chains, starting at chain d. -/
def Slice (t : MachineState) (f d count : Nat) (ys : Leaf) :=
  ∀ i < count, ∀ j < Top.width (d+i),
    Stored t (LeafMark.index f (d+i) j) ((ys.getD i []).getD j 0)

theorem chains (path : LeafAll.Via .sign h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    let ys := evalWithAnswerFn h (Top.chains f (coefsOf n X) count d es)
    Slice t f d count ys ∧ Ends t 22 (es ++ endpoints ys) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count
    refine ⟨fun i hi => False.elim (by omega), ?_⟩
    change Ends u 22 (es ++ [])
    rwa [List.append_nil]
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have stop' : d+1+count = 22 := by omega
      have m := from_table q hd a ends
      obtain ⟨tail,fini⟩ := ih stop' (a.next q hd) (ends.extend q hd m.endpoint)
      have later := Retained.chains rest a.bound stop'
      simp only [Top.chains,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      refine ⟨?_,?_⟩
      · rintro (_|i) hi j hj
        · change j < Top.width d at hj
          have small : j ≤ LeafMark.last d := by rw [HT3Disclose.last_eq]; omega
          rw [Nat.add_zero,List.getD_cons_zero,stored_iff,later.keep _ (by
            rw [← next_chain]; unfold LeafMark.index; omega)]
          simpa only [Nat.zero_add] using stored_iff.mp (m.saved j small)
        · rw [List.getD_cons_succ]
          rw [show d+(i+1) = d+1+i by omega] at hj ⊢
          exact tail i (by omega) j hj
      · rw [List.append_assoc] at fini
        exact fini

theorem leaf (path : LeafAll.Via .sign h f n 0 s t) (a : Inputs s f n X) :
    let lf := evalWithAnswerFn h (Top.leafMarks f (coefsOf n X))
    HT3Disclose.Loaded t f lf ∧ Ends t 22 (endpoints lf) := by
  have full (lf : Leaf) (p : Slice t f 0 22 lf ∧ Ends t 22 ([] ++ endpoints lf)) :
      HT3Disclose.Loaded t f lf ∧ Ends t 22 (endpoints lf) := by
    refine ⟨?_,p.2⟩
    simpa only [Slice,HT3Disclose.Loaded,Nat.zero_add] using p.1
  unfold Top.leafMarks
  exact full _ (chains (count := 22) (es := []) path rfl a ⟨rfl,by simp⟩)

#print axioms Ends.extend_mode
#print axioms Ends.extend
#print axioms chains
#print axioms leaf
end Alias29.U2752.Signer.HT3Marks
