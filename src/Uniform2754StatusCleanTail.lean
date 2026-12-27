import Uniform2754StatusCloser
/-!
# Status §2.3, per-hash route: the clean tails

`final_clean`: a `Keygen.FinalPath` from `u` whose ideal program is clean on h makes every run
from `u` clean (`CleanAfter`). `root_qall`: every query of `Pk.root p` lies outside L, A and M.
`tail_root_clean`: the `root` tail of `HT3.Launch.Tail` is `CleanAfter` on every h.

The `pack` tail carries an arbitrary program `pk`, so its cleanness cannot be read off `Tail`. The
named input `CleanMiddle` therefore keeps `CleanAfter` at its end state instead of a `Tail`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (QAll)

variable {im : Image} {h : Hash} {P : Query → Prop} {s t u : MachineState} {k c : Nat}

theorem qall_path {α : Type} (p : OracleComp HashSpec α) (hp : QAll P p) : PathAll h P p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q f ih =>
    change P q ∧ ∀ v, QAll P (f v) at hp
    exact ⟨hp.1, ih _ (hp.2 _)⟩

theorem CleanAfter.steps (st : Steps im u k c t) (ht : CleanAfter im h P t) : CleanAfter im h P u := by
  intro fuel
  by_cases hf : k ≤ fuel
  · rw [show fuel = (fuel - k) + k by omega, st.execute, pathAll_map]
    exact ht _
  · apply path_prefix fuel u (k - fuel)
    rw [show fuel + (k - fuel) = 0 + k by omega, st.execute, pathAll_map]
    trivial

theorem CleanAfter.halt (op : fetch im t = some (.base .ECALL)) (mode : t.getReg .x5 = 1#64) :
    CleanAfter im h P t := by
  intro fuel
  cases fuel with
  | zero => trivial
  | succ f => exact halt_clean f op mode

theorem CleanAfter.call (op : fetch im t = some (.base .ECALL)) (mode : t.getReg .x5 = 0)
    (valid : hashArgumentsValid t = true) (hP : P (hashInput t))
    (next : CleanAfter im h P (writeHash t (h (hashInput t)))) : CleanAfter im h P t := by
  intro fuel
  cases fuel with
  | zero => trivial
  | succ f =>
    rw [execute_hash f op mode valid]
    exact ⟨hP, (pathAll_map h P _ _).2 (next f)⟩

theorem final_clean {S : Submission} {p : OracleComp HashSpec PublicKey} {n aux : Nat}
    (path : Alias29.U2752.Keygen.FinalPath S u p n aux) :
    PathAll h P p → CleanAfter (S.image .keygen) h P u := by
  induction path with
  | finish st _ out =>
    intro _
    exact CleanAfter.steps st (CleanAfter.halt out.1 out.2.1)
  | @hash u t q f k b n aux st _ op mode args input _ _ ih =>
    intro hp
    change P q ∧ PathAll h P (f (h q)) at hp
    subst input
    exact CleanAfter.steps st (CleanAfter.call op mode args hp.1 (ih _ hp.2))

#print axioms qall_path
#print axioms final_clean

end Uniform2754.StatusPath

namespace Alias29.U2752.HT3.Launch.StatusClean
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.StatusPath
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
  (QAll qall_hQuery qall_pure root_headers merge_word repeat_word0 repeat_word1)

theorem root_qall (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node) :
    QAll Off (_root_.Alias29.Images.Pk.root p) := by
  unfold _root_.Alias29.Images.Pk.root
  refine qall_hQuery _ _ _ (root_headers _ (Or.inl (merge_word p))) fun a => ?_
  unfold _root_.Alias29.Images.Pk.repeats
  refine qall_hQuery _ _ _ (root_headers _ (Or.inr (Or.inl (repeat_word0 a)))) fun b => ?_
  exact qall_hQuery _ _ _ (root_headers _ (Or.inr (Or.inr (repeat_word1 b)))) fun _ => qall_pure _ _

/-- The `root` tail: both the miss and the hit end in a `FinalPath` to `Pk.root`. -/
theorem tail_root_clean {t : MachineState} {m n : Nat} (ready : Root.Ready t 0x1148 0x1020 m n)
    (align : ∀ i j, TopCombine.First (TopBatch.prepared t) m n i j → Root.Aligned t i j)
    (h : Hash) : CleanAfter Keygen.Image2752.image h Off t := by
  rcases Root.keygen ready align with ⟨_,path⟩ | ⟨_,_,_,_,path⟩
  · exact final_clean path (qall_path _ (root_qall _))
  · exact final_clean path (qall_path _ (root_qall _))

#print axioms root_qall
#print axioms tail_root_clean

end Alias29.U2752.HT3.Launch.StatusClean
