import SignRouteBatchScan

/-! Exhaust the right and left lists using strict progress of byte
addresses. Offers are charged by the existing lower-tree restart loop. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (read Kept Valid Row Outer leftMore rightMore pointed)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

variable {l : Layer} {s t u : MachineState} {p : Place} {h : Hash} {x y : Word}

variable {d : MachineState}

theorem rightWalk {s : MachineState} (g : Grid p l d) (r : Inner l d s) :
    Reached h p l d s ∨ ∃ t k, Steps image s k k t ∧ Transfer s t ∧ Left l d t ∧
      (t.getReg .x29).toNat = (s.getReg .x29).toNat + 4 := by
  cases more : rightMore s
  · obtain ⟨t,e,w,next,inc⟩ := next_left g r more
    exact .inr ⟨t,4,e,w,next,inc⟩
  rcases compare (h := h) g r more with done | ⟨t,k,e,w,next,inc,stay⟩
  · exact .inl done
  rcases rightWalk g next with stop | ⟨u,j,f,v,ready,step⟩
  · exact .inl (stop.pre e w)
  exact .inr ⟨u,k+j,e.trans f,chain w v,ready,by rw [step,stay]⟩
termination_by (rightEnd d).toNat - (s.getReg .x31).toNat
decreasing_by
  have lt := (r.live more).2
  omega

theorem leftWalk {s : MachineState} (g : Grid p l d) (r : Left l d s) :
    Reached h p l d s := by
  cases more : leftMore s
  · obtain ⟨t,e,w,stop,no⟩ := missed (p := p) (h := h) r more
    exact ⟨t,.steps e,w,stop,fun u again => (no u again).elim⟩
  obtain ⟨t,e,w,next,stay⟩ := next_row g r more
  rcases rightWalk (h := h) g next with stop | ⟨u,j,f,v,ready,step⟩
  · exact stop.pre e w
  exact ((leftWalk g ready).pre f v).pre e w
termination_by (leftEnd d).toNat - (s.getReg .x29).toNat
decreasing_by
  have lt := next.rowPos.2
  rw [stay] at lt step
  omega

theorem continue_right (g : Grid p l d) (r : Inner l d s) : Reached h p l d s := by
  rcases rightWalk (h := h) g r with stop | ⟨t,k,e,w,next,_⟩
  · exact stop
  exact (leftWalk g next).pre e w

/-- At this root both lists are complete. No tip or parent-node query
is required to find the next candidate. -/
def scanning (l : Layer) (d s : MachineState) (budget : Nat) :=
  budget = 0 ∧ (Started l d s ∨ Inner l d s)

theorem search (g : Grid p l d) : Search h p l (scanning l d) := by
  intro s budget init _
  obtain ⟨rfl,ready⟩ := init
  have hit : Reached h p l d s := by
    rcases ready with start | inner
    · obtain ⟨t,e,w,next⟩ := opened g start
      exact (leftWalk g next).pre e w
    · exact continue_right g inner
  obtain ⟨t,run,tr,stop,next⟩ := hit
  exact ⟨t,0,0,run,le_rfl,tr,stop,fun u again => ⟨rfl,.inr (next u again)⟩⟩

/-- The initial heap may be chosen when construction of the two lists
finishes. No fixed heap is required when composing the search. -/
def Pending (p : Place) (l : Layer) (s : MachineState) (budget : Nat) :=
  ∃ d, Grid p l d ∧ scanning l d s budget

theorem pending_search : Search h p l (Pending p l) := by
  rintro s budget ⟨d,g,init⟩ env
  obtain ⟨u,k,b,e,le,tr,stop,next⟩ := search (h := h) g s budget init env
  exact ⟨u,k,b,e,le,tr,stop,fun t again => ⟨d,g,next t again⟩⟩

theorem pending (g : Grid p l s) (pc : s.pc = atPC l 318)
    (ctrl : s.getReg .x3 = 0xb2000) (node : s.getReg .x4 = 0x92040)
    (root : s.getReg .x6 = 0x92040) : Pending p l s 0 :=
  ⟨s,g,rfl,.inl ⟨⟨ctrl,node,root,fun _ _ => rfl⟩,pc⟩⟩

/-- From the second-pass combine label to the real caller return,
including any number of skips, declines and resumed list scans. -/
theorem run (h : Hash) (g : Grid p l d) (start : Started l d s) (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ k ≤ slots s ∧ End p l s t := by
  obtain ⟨t,k,e,le,out⟩ := loop (search (h := h) g) (b := 0) ⟨rfl,.inl start⟩ env
  exact ⟨t,k,e,by simpa only [Nat.zero_add] using le,out⟩

#print axioms rightWalk
#print axioms leftWalk
#print axioms search
#print axioms pending_search
#print axioms run
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
