import Uniform2754StatusCleanFold
import LeafAllLoop
/-!
# Status §2.3, per-hash route: all 22 HT3 chains of a leaf are clean

The clean twin of `LeafAll.one` and `LeafAll.all_chains`. The polynomial setup before each chain
(`LeafAll.prepare`) is ordinary instructions, with no HASH, and leaves `x30` equal to the chain
header (`ChainExit.hdr`), whose low twelve bits are zero (`header_low`). The instruction count is
the same as in `all_chains`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath.Mark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain prepare instr instructions chain_prices)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {f k d : Nat}

/-- The clean twin of `LeafAll.one`. -/
theorem clean_next (cur : AtChain m s f k d) (hd : d < 22) (hf : f < 412)
    (pos : 0 < k) (bound : k ≤ 25) (h : Hash) :
    ∃ u, CleanRuns m.image h Off s u (22+46*k + instr m d) ∧ AtChain m u f k (d+1) := by
  obtain ⟨t, setup, out, ready⟩ := prepare cur hd pos bound
  have h30 : (t.getReg .x30).toNat % 4096 = 0 := by rw [out.hdr]; exact header_low s
  obtain ⟨u, run, done⟩ := clean_chain ⟨d,hd⟩ ready h30 hf h
  have r : RegsPreserved Alias29.U2752.LeafAll.loopRegs s u :=
    out.regs.trans done.regs (by decide) (by decide)
  have e : instr m d = (chainPrice m ⟨d,hd⟩).1 := by rw [Alias29.U2752.LeafAll.instr, dif_pos hd]
  rw [e]
  exact ⟨u, (CleanRuns.ordinary setup).trans run, done.pc, ⟨(r _ (by decide)).trans cur.ports.mode,
    (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
    (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
    (r _ (by decide)).trans cur.top, (r _ (by decide)).trans cur.ends, done.digit, done.ptr⟩

theorem clean_walk (cur : AtChain m s f k d) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (h : Hash) (n : Nat) (stop : d+n = 22) :
    ∃ t, CleanRuns m.image h Off s t ((22+46*k)*n + Fold.total (instr m) d n) ∧
      AtChain m t f k 22 := by
  induction n generalizing s d with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    exact ⟨s, fun _ hu => hu, cur⟩
  | succ n ih =>
    have hd : d < 22 := by omega
    obtain ⟨u, su, next⟩ := clean_next cur hd hf pos bound h
    obtain ⟨t, ut, exit⟩ := ih next (by omega)
    have run := su.trans ut
    have e : (22+46*k)*(n+1) + Fold.total (instr m) d (n+1) =
        (22+46*k + instr m d) + ((22+46*k)*n + Fold.total (instr m) (d+1) n) := by
      rw [Fold.total.eq_2, Nat.mul_succ]; omega
    rw [e]
    exact ⟨t, run, exit⟩

/-- The clean twin of `all_chains`: the 22 chains of one leaf, with the same count. -/
theorem clean_all (cur : AtChain m s f k 0) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (h : Hash) :
    ∃ t, CleanRuns m.image h Off s t ((22+46*k)*22 + instructions m) ∧ AtChain m t f k 22 := by
  obtain ⟨t, run, exit⟩ := clean_walk cur hf pos bound h 22 rfl
  rw [(chain_prices m).1] at run
  exact ⟨t, run, exit⟩

#print axioms clean_next
#print axioms clean_all

end Uniform2754.StatusPath.Mark
