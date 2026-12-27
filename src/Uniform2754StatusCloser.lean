import Uniform2754StatusCleanCarry
import HT3LaunchBound2752
/-!
# Status §2.3, per-hash route: the closer

`path_prefix`: a clean run of `a + b` steps is clean for its first `a` steps.
`CleanAfter im h P t`: every run from `t`, at every fuel, is clean on h.
`CleanAfter.back`: a clean segment with its per-hash `Runs` equation carries `CleanAfter` back
from its end state to its start.

`CleanMiddle sk h` is the one named input. It is the clean form of `HT3.Launch.Middle`: from
every `Loaded` state at the first parent seek, some run segment reaches a state from which every
run is clean, and that segment is itself clean. The traversal it needs is open on main
(`HT3.Launch.Middle` is only a hypothesis there).

`keygen_avoids`: from `CleanMiddle` for every h, the keygen program of the submission avoids
L ∪ A ∪ M. This is the `Avoids` form the `pk` field takes (`htree`).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {h : Hash} {P : Query → Prop} {s t : MachineState} {i c d : Nat}

private theorem pure_path' {α : Type} {p : OracleComp HashSpec α} (e : ∃ a, p = pure a) :
    PathAll h P p := by
  obtain ⟨a, rfl⟩ := e
  trivial

theorem path_prefix : ∀ (a : Nat) (s : MachineState) (b : Nat),
    PathAll h P (Riscv.execute im (a + b) s) → PathAll h P (Riscv.execute im a s) := by
  intro a
  induction a with
  | zero => intro s b _; trivial
  | succ n ih =>
    intro s b long
    rw [show n + 1 + b = (n + b) + 1 by omega] at long
    rcases hf : fetch im s with _ | i
    · exact pure_path' ⟨_, by simp [Riscv.execute, hf] <;> rfl⟩
    · rcases Classical.em (i = .base .ECALL) with hE | hE
      · subst hE
        by_cases h0 : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
        · rw [execute_hash n hf h0.1 h0.2]
          rw [execute_hash (n + b) hf h0.1 h0.2] at long
          rw [pathAll_bind] at long ⊢
          refine ⟨long.1, ?_⟩
          rw [pathAll_map] at long ⊢
          exact ih _ b long.2
        · by_cases h1 : s.getReg .x5 = 1#64
          · exact pure_path' ⟨_, execute_halt n hf h1⟩
          · by_cases h0' : s.getReg .x5 = 0
            · have hv : hashArgumentsValid s = false := by
                cases hvv : hashArgumentsValid s
                · rfl
                · exact absurd ⟨h0', hvv⟩ h0
              have h0'' : s.getReg .x5 = 0#64 := h0'
              have h1' : s.getReg .x5 ≠ 1#64 := by rw [h0'']; decide
              exact pure_path' ⟨_, by simp [Riscv.execute, hf, h0'', hv, h1'] <;> rfl⟩
            · have h0'' : s.getReg .x5 ≠ 0#64 := h0'
              exact pure_path' ⟨_, by simp [Riscv.execute, hf, h0'', h1] <;> rfl⟩
      · rcases hs : ordinaryStep s i with _ | t
        · refine pure_path' ⟨{ exit := .failure, state := s, cycles := 1, compressions := 0 }, ?_⟩
          cases i with
          | base j =>
            cases j <;> first | exact absurd rfl hE | simp_all [Riscv.execute]
          | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
          | sraiw rd rs sh => simp [Riscv.execute, hf, hs]
        · rw [execute_ordinary n hf hs, pathAll_map]
          rw [execute_ordinary (n + b) hf hs, pathAll_map] at long
          exact ih t b long

/-- Every run from `t`, at every fuel, is clean on `h`. -/
def CleanAfter (im : Image) (h : Hash) (P : Query → Prop) (t : MachineState) : Prop :=
  ∀ fuel, PathAll h P (Riscv.execute im fuel t)

theorem CleanAfter.back (hc : Clean im h P s i)
    (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+i) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge c d)
    (ht : CleanAfter im h P t) : CleanAfter im h P s := by
  intro fuel
  by_cases hf : i ≤ fuel
  · rw [show fuel = (fuel - i) + i by omega]
    exact retarget hc run (fuel - i) (ht _)
  · apply path_prefix fuel s (i - fuel)
    rw [show fuel + (i - fuel) = i by omega]
    exact hc.path

#print axioms path_prefix
#print axioms CleanAfter.back

end Uniform2754.StatusPath

namespace Alias29.U2752.HT3.Launch.StatusClean
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
open Uniform2754.StatusPath
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (IsLocal SeedOrMsg Avoids)

/-- NAMED INPUT. The clean form of `HT3.Launch.Middle`: from every `Loaded` state at the first
parent seek, a clean run segment reaches a state from which every run is clean. -/
def CleanMiddle (sk : SecretKey) (h : Hash) : Prop :=
  ∀ s, Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
      (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) s →
    ∃ t i j k, Runs .keygen h s t i j k ∧ Clean Keygen.Image2752.image h Off s i ∧
      CleanAfter Keygen.Image2752.image h Off t

/-- With `CleanMiddle` on every h, the keygen program of the submission avoids L ∪ A ∪ M. -/
theorem keygen_avoids (sk : SecretKey) (hm : ∀ h, CleanMiddle sk h) :
    Avoids (fun q => IsLocal q ∨ SeedOrMsg q)
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen sk) := by
  apply machine_avoids
  intro h
  obtain ⟨w,i,j,run,ld,cl⟩ := clean_keygen_loaded Signer.image Verifier.image sk h
  obtain ⟨t,a,b,k,r2,c2,ca⟩ := hm h w ld
  exact CleanAfter.back cl run (CleanAfter.back c2 r2 ca) CYCLE_LIMIT

#print axioms keygen_avoids

end Alias29.U2752.HT3.Launch.StatusClean
