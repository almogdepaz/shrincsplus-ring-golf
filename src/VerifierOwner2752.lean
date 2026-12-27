import VerifierOwnerRoute

/-! Join the last ring sibling to the owner-root call and the first
path reader. The exact call inputs use the direction from row zero
and its live owner and completed sibling. -/
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open OracleComp
open RingSibling (leftLabel rightLabel result)

def lastQuery (h : Hash) (s : MachineState) :=
  let w := s.getMem (Forward.slot 0)
  let x := RingSibling.node s
  let y := result h s 0
  packet (address s) (leftLabel w x y) (rightLabel w x y)

variable {s t u : MachineState} {h : Hash}

theorem ordered (d : RingSibling.Done h s t 0) : query t = lastQuery h s := by
  rw [query,d.left,d.right,address,d.mem 4320 (by decide),d.mem 4368 (by decide)]
  rfl

/-- Starting after the last owner unary, run the sibling calls, order
the pair, issue the owner root and initialize the path pointers. -/
theorem fromLast (h : Hash) (hp : s.pc = 7040) (p : RingSibling.Pointers s 0)
    (ports : RingSibling.Ports s) :
    let w := s.getMem (Forward.slot 0)
    ∃ t u, RingSibling.Done h s t 0 ∧ Ready t u (h (lastQuery h s)) ∧
      (∀ q, Away q → u.getMem q = s.getMem q) ∧
      FixedSegment image h (Eq u) s (RingSibling.digit w + 1) (RingSibling.ordinary w + 53) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 51 + RingSibling.instructions w) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (RingSibling.cycles w + 183)
          (RingSibling.digit w + 1) := by
  obtain ⟨t,d,front,first⟩ := RingSibling.execute h hp p (by decide) ports
  obtain ⟨u,ready,back,last⟩ := execute h d.next.pc
  rw [ordered d] at ready
  refine ⟨t,u,d,ready,?_,front.bind (by rintro _ rfl;exact back),fun fuel => ?_⟩
  · intro q far
    have safe : RingSibling.Safe q := far.imp_right fun h => .inr (.inr h)
    exact (ready.mem q far).trans (d.mem _ safe)
  · rw [first,last,Execution.charge_charge]

#print axioms ordered
#print axioms fromLast
end Alias29.U2752.Verifier.OwnerRoot
