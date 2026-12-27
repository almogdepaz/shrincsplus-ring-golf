import HT3CoeffGroup

/-! Read every HT3 group at the same final state. Later groups leave
earlier retained marks and exported triples intact. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits limbs prologue)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open LeafAll (Groups Returned AtPorts)
variable {s t : MachineState} {g k f : Nat} {h : Hash} {seed : BitVec 128}
    {ra sp : Word}

theorem Kept.groups (path : Groups .sign h seed g s t) (hg : g ≤ 34) :
    Kept s t (12*g) := by
  refine ⟨(Retained.groups (n := 34-g) path (by omega)).keep,?_⟩
  intro p lo hi
  apply path.frame
  unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    LeafAll.OutsideLoop Outside
  exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
    by omega,by omega⟩

theorem groups (path : Groups .sign h seed g s t) (lo : g ≤ k) (hk : k < 35) :
    Outputs h t k 0 (number h seed k) := by
  induction path with
  | last q =>
    have : k = 34 := by omega
    subst k
    exact from_part q
  | @next g s u v t hg q rest ih =>
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst k
      intro j _ hj
      have out := from_part q j (Nat.zero_le _) hj
      apply out.keep (Kept.groups rest (by omega))
      · unfold LeafMark.size at hj
        omega
      · omega
    · exact ih lt

def idealLeaf (h : Hash) (seed : BitVec 128) (f : Nat) : Top.Leaf :=
  evalWithAnswerFn h (Top.leafMarks f (coefsOf (digits (f/12)) (number h seed (f/12))))

theorem returned (q : Returned .sign h seed s t) (hf : f < 412) :
    Output t f (idealLeaf h seed f) := by
  obtain ⟨_,_,path⟩ := q.trace
  have out := groups path (k := f/12) (Nat.zero_le _) (by omega) (f%12) (Nat.zero_le _)
    (by unfold LeafMark.size; omega)
  unfold HT3Marks.value at out
  rw [show 12*(f/12)+f%12 = f by omega] at out
  exact out

theorem Kept.ports {pc : Word} (p : TopCall.Ports pc s t) : Kept s t 412 := by
  have keep : Retained.Kept s t := by
    apply Retained.Kept.of_frame
    intro z hz
    have far := hz.1
    apply p.frame <;> rintro rfl <;> exact absurd far (by decide)
  refine ⟨keep,?_⟩
  intro a lo hi
  apply p.frame
  · rintro rfl
    exact absurd hi (by decide)
  · rintro rfl
    exact absurd lo (by decide)

/-- After the return, even the setup of the caller's next packet
preserves the two results for every leaf. -/
theorem at_ports (q : AtPorts .sign h seed ra sp t) (hf : f < 412) :
    Output t f (idealLeaf h seed f) := by
  obtain ⟨_,_,done,p⟩ := q.trace
  exact (returned done hf).keep (Kept.ports p) hf le_rfl

#print axioms groups
#print axioms returned
#print axioms at_ports
end Alias29.U2752.Signer.HT3Coeff
