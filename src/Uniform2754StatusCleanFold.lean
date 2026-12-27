import Uniform2754StatusCleanMark
import LeafFoldChains
/-!
# Status §2.3, per-hash route: the absorbing HT3 chains are clean

The clean twin of `LeafMark.Fold.run` (digits 13 to 21), and `clean_chain`, the clean twin of
`LeafMark.chain_run` for all 22 digits. The chain query again has word zero
`x15<<40 | x29<<33 | x30`, with `x30` the chain header, preserved by every round.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath.Mark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafMark.Fold (roundSteps total select_pair modified changed chainSteps)
open Alias29.U2752.LeafMark (chainPrice)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {f k : Nat}

theorem fold_one (i : Fin 9) (ready : Ready m s f (13+i.val) k)
    (h30 : (s.getReg .x30).toNat % 4096 = 0) (hf : f < 412) (hk : k < 42) (h : Hash) :
    ∃ t, CleanRuns m.image h Off s t (roundSteps m i k) ∧
      Ready m t f (13+i.val) (k+1) ∧ RegsPreserved modified s t := by
  have hd : 13+i.val < 22 := by omega
  have lessLast : k < last (13+i.val) := by simp [last, hk]
  obtain ⟨b, sb, pc, ptr, rb, _⟩ :=
    mark ready.pc hf hd lessLast.le ready.step ready.stop ready.ptr
  rw [if_neg lessLast.ne] at pc
  obtain ⟨r, br, pr, rr, _⟩ := select_run pc
    ((rb .x9 (by cases m <;> decide)).trans ready.digit) hd
  rw [if_neg (by omega)] at pr
  have beforeRoute (x : Reg) (hx : x ∉ [.x6,.x20,.x24]) : r.getReg x = s.getReg x := by
    simp at hx
    exact (rr x (by simp [hx.2.1])).trans (rb x (by cases m <;> simp [changes, hx.1, hx.2.2]))
  obtain ⟨u, ru, pu, pair⟩ := select_pair (m := m) i hk pr
    ((beforeRoute _ (by decide)).trans ready.digit) ((beforeRoute _ (by decide)).trans ready.step)
    ((beforeRoute _ (by decide)).trans ready.ports.input)
    ((beforeRoute _ (by decide)).trans ready.ends)
  have beforePack (x : Reg) (hx : x ∉ [.x6,.x15,.x20,.x21,.x22,.x24]) :
      u.getReg x = s.getReg x := by
    simp at hx
    exact (pair.regs x (by simp [changed,hx])).trans (beforeRoute _ (by simp [hx]))
  have ports : Ports u := ⟨(beforePack _ (by decide)).trans ready.ports.mode,
    (beforePack _ (by decide)).trans ready.ports.input, (beforePack _ (by decide)).trans ready.ports.len,
    (beforePack _ (by decide)).trans ready.ports.output, (beforePack _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨q, uq, pq, op, ports', valid, query, qr, _⟩ := header_tree pu ports
  obtain ⟨v, qv, pv, step, _, rv, _⟩ := answer_run pq ports' (h (hashInput q))
  have off : Off (hashInput q) := by
    rw [query]
    exact chain_off u (by rw [beforePack _ (by decide)]; exact h30)
  have all := ((CleanRuns.ordinary (h := h) (P := Off) (((sb.trans br).trans ru).trans uq)).trans
    (CleanRuns.call (h := h) op ports'.mode valid off)).trans (CleanRuns.ordinary qv)
  have len : roundSteps m i k = leftCost m + 1 + 2 + Alias29.U2752.LeafMark.Fold.steps i k + 7 + 1 + 11 := by
    unfold roundSteps; omega
  rw [← len] at all
  have carry (x : Reg) (hx : x ∉ [.x13,.x14,.x15,.x20,.x21,.x22,.x29]) :
      v.getReg x = b.getReg x := by
    simp at hx
    exact (rv x (by simp [scratch,hx])).trans ((qr x (by simp [hx])).trans
      ((pair.regs x (by simp [changed,hx])).trans (rr x (by simp [hx]))))
  have frame (x : Reg) (hx : x ∉ [.x6,.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]) :
      v.getReg x = s.getReg x := by
    simp at hx
    exact (carry x (by simp [hx])).trans (rb x (by cases m <;> simp [changes,hx]))
  refine ⟨v, all, ⟨pv, ⟨(frame _ (by decide)).trans ready.ports.mode,
    (frame _ (by decide)).trans ready.ports.input, (frame _ (by decide)).trans ready.ports.len,
    (frame _ (by decide)).trans ready.ports.output, (frame _ (by decide)).trans ready.ports.radix⟩,
    (frame _ (by decide)).trans ready.ends, (frame _ (by decide)).trans ready.digit, ?_,
    (frame _ (by decide)).trans ready.stop, ?_⟩, ?_⟩
  · rw [step, qr _ (by decide), beforePack _ (by decide), ready.step, BitVec.ofNat_add]
    rfl
  · intro sign
    rw [carry _ (by decide), carry _ (by decide)]
    exact ptr sign
  · intro x hx
    simp [modified] at hx
    exact frame x (by simp [hx])

theorem fold_rounds (i : Fin 9) (ready : Ready m s f (13+i.val) k)
    (h30 : (s.getReg .x30).toNat % 4096 = 0) (hf : f < 412) (h : Hash) (n : Nat)
    (endAt : k+n = 42) :
    ∃ t, CleanRuns m.image h Off s t (total (roundSteps m i) k n) ∧
      Ready m t f (13+i.val) 42 ∧ RegsPreserved modified s t := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst k
    exact ⟨s, fun _ hu => hu, ready, .refl _ _⟩
  | succ n ih =>
    obtain ⟨u, su, next, ru⟩ := fold_one i ready h30 hf (by omega) h
    have u30 : (u.getReg .x30).toNat % 4096 = 0 := by rw [ru _ (by decide)]; exact h30
    obtain ⟨t, ut, exit, rt⟩ := ih next u30 (by omega)
    refine ⟨t, ?_, exit, fun r hr => (rt r hr).trans (ru r hr)⟩
    rw [total]
    exact su.trans ut

/-- What a clean chain keeps: `Complete` without the memory frame. -/
structure Kept (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
  pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  ptr : Pointers m t (index f (d+1) 0)
  regs : RegsPreserved modified s t
  lo : t.getMem (endpointAddr d) = t.getReg .x13
  mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
  hi : t.getMem (endpointAddr d + 16) = t.getReg .x15

/-- The clean twin of `chain_run`, for every digit. -/
theorem clean_chain (d : Fin 22) (ready : Ready m s f d.val 0)
    (h30 : (s.getReg .x30).toNat % 4096 = 0) (hf : f < 412) (h : Hash) :
    ∃ t, CleanRuns m.image h Off s t (chainPrice m d).1 ∧ Kept m s t f d.val := by
  by_cases small : d.val < 13
  · obtain ⟨t, run, done⟩ := clean_plain ready h30 hf small h
    have e : (chainPrice m d).1 = (leftCost m + 22)*last d.val + (leftCost m + 10) := by
      unfold chainPrice; rw [dif_pos small]
    rw [e]
    refine ⟨t, run, done.pc, done.digit, done.ptr, ?_, done.lo, done.mid, done.hi⟩
    intro r hr
    exact done.regs r (by simp [modified] at hr; simp [dirty,hr])
  · let i : Fin 9 := ⟨d.val-13, by omega⟩
    have eq : 13+i.val = d.val := by unfold i; simp; omega
    have start : Ready m s f (13+i.val) 0 := eq.symm ▸ ready
    obtain ⟨u, su, exit, ru⟩ := fold_rounds i start h30 hf h 42 rfl
    have lastStep : last (13+i.val) = 42 := by simp [last]
    rw [← lastStep] at exit
    obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
    rw [eq] at done
    have e : (chainPrice m d).1 = total (roundSteps m i) 0 42 + (leftCost m + 10) := by
      have c : (chainPrice m d).1 = (Fold.price i).1 + 43 * leftCost m := by
        unfold chainPrice; rw [dif_neg small]
      rw [c]
      obtain ⟨a, _, b, _⟩ := Fold.exact_price i
      cases m with
      | keygen => unfold chainSteps at a; simp [leftCost] at a ⊢; omega
      | sign => unfold chainSteps at b; simp [leftCost] at b ⊢; omega
    rw [e]
    refine ⟨t, su.trans (CleanRuns.ordinary ut), done.pc, done.digit, done.ptr, ?_,
      done.lo, done.mid, done.hi⟩
    intro r hr
    exact (done.regs _ (by simp [modified] at hr; simp [dirty,hr])).trans (ru _ hr)

#print axioms fold_one
#print axioms clean_chain

end Uniform2754.StatusPath.Mark
