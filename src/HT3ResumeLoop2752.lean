import HT3ResumeRow2752
import HT3ResumeInsert2752

/-! Pending draws before a full handler. On a miss STEP increases.
On a successful comparison the query consumes one block and one
remaining record regardless of the reply. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

variable {limit cap limit' cap' : Nat}

theorem weaken (p : Run im s ra limit cap) (steps : limit ≤ limit') (calls : cap ≤ cap') :
    Run im s ra limit' cap' := by
  obtain ⟨tree,sim⟩ := p
  exact ⟨tree,sim.conseq steps (fun _ _ _ h _ =>
    ⟨h.pc,h.status,h.nodes,h.blocks.trans calls,h.calls,h.price⟩)⟩

def rank (l : Level) (s : MachineState) (n : Nat) := (2984 - step l s) + (l.cap - n)
def budget (fuel : Nat) := 26 + 2147530*fuel

/-- The continuation sees the actual final END, intact earlier fields
and mode one, even if the pass required several hits on a single row. -/
theorem loop (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) (fuel : Nat) (le : rank l s n ≤ fuel)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → Run im t ra limit cap) :
    Run im s ra (budget fuel + limit) (l.cap-n + cap) := by
  induction fuel using Nat.strong_induction_on generalizing s n with
  | h fuel ih =>
    obtain ⟨u,k,front,short,keep,frame,dest⟩ := prepare code pc v
    have a := v.move keep frame
    have prior : Kept l s u := .of_seek keep frame
    rcases dest with full|⟨start,r,room⟩
    · exact Run.pre front (weaken (rest u n full a prior) le_rfl (Nat.le_add_left _ _))
        (by unfold budget; omega)
    obtain ⟨t,j,scan,bound,change⟩ := row code start a r
    have history := prior.trans change.kept
    have eq : step l u = step l s := read_congr keep.mem _
    have lt := r.bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases change.act with ⟨here,inc⟩|⟨here,same,pair⟩
    · have next := ih _ pos here change.next (by unfold rank; omega)
        (fun q m pc' data kept => rest q m pc' data (history.trans kept))
      exact Run.pre (front.trans scan) next (by unfold budget; omega)
    have cost : l.cap-n + cap = 1 + (l.cap-(n+1) + cap) := by omega
    rw [cost]
    have hi : n ≤ 7183 := room.le.trans (by cases l <;> decide)
    refine Run.pre (front.trans scan)
      (PendingRead.request_table code here change.next.table.1 pair hi
        (budget (fuel-1)+limit) _ ?_) (by unfold budget; omega)
    intro ans q out
    obtain ⟨next,stable,active,mark⟩ := inserted change.next room out
    exact ih _ pos next active (by unfold rank; omega)
      (fun w m pc' data kept => rest w m pc' data ((history.trans stable).trans kept))

theorem drain (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → Run im t ra limit cap) :
    Run im s ra (budget (2984+l.cap)+limit) (l.cap-n+cap) :=
  loop code pc v _ (by unfold rank; omega) rest

#print axioms loop
#print axioms drain
end Alias29.U2752.HT3.Resume
