import Uniform2752GiveUpMarks
import Uniform2752KeyTreeLayer

/-!
# Referee obligations (c), and (a) assembled, for the mark conditioning

`Uniform2752GiveUpMarks` replaces the key event `lost` by `lostMu lost K μOf μ` (the referee's
conditioning, relayed 27 Dec). Two of the referee's added obligations are closed here.

* (c) `covers_lostMu`: the footprint of `withKeyEvent (lostMu …) (images2752.run .sign (sk,m))`
  lies in `signDomain images2752 sk m (lostMu …) μ visit`. This is by definition: `signDomain` is
  the table union that footprint (`Uniform2752GiveUpSigning.signDomain`).
* (a), assembled: `key_sep_lostMu` gives the `key_sep` field of `Inputs` at `lostMu` from `lost`'s
  own `key_sep` and the key tree's tag, `QAll KeyTag K` (`Uniform2752KeyTreeSep`). For the image,
  `K = Top.root S sk` and `key_sep_lostMu_root` takes the held scan's tag as a named input.

Tools: `qall_of_footprint` (the converse of `footprint_of_qall`: a footprint inside `P` gives
`QAll P`), `qall_notMsg_of_keyTag`.

Jointly satisfiable: the hypotheses are `lost`'s `key_sep` (true at `lost := pure true`, whose
footprint is empty) and the scan tag (true for a scan making no queries).
-/

namespace Uniform2752.KeyTreeSep
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.GiveUp.Marks (lostMu)
set_option autoImplicit false
attribute [local irreducible] footprint

/-- A footprint inside `P` gives `QAll P`. -/
theorem qall_of_footprint (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α)
    (hp : ∀ q ∈ footprint (liftM p : OracleComp World α), P q) : QAll P p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact qall_pure P a
  | query_bind u k ih =>
    have hp' : ∀ q ∈ footprint ((liftM (World.query (.inr u)) : OracleComp World _) >>=
        fun a => liftM (k a)), P q := by
      intro q hq
      apply hp q
      change q ∈ footprint (liftM (Alias29.Contest.hQuery u >>= k) : OracleComp World α)
      simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind]
      exact hq
    refine qall_query P u k (hp' u ((mem_footprint_query_inr u _ u).mpr (Or.inl rfl))) ?_
    intro v
    exact ih v fun q hq => hp' q ((mem_footprint_query_inr u _ q).mpr (Or.inr ⟨v, hq⟩))

theorem qall_notMsg_of_keyTag (s : RiscvZkvm.Rv64.MachineState) {α : Type}
    (p : OracleComp HashSpec α) (hp : QAll KeyTag p) :
    QAll (fun q => q ∉ Set.range (SaltWire.message s)) p := by
  apply qall_of_footprint
  intro q hq hr
  obtain ⟨r, e⟩ := hr
  have ht := footprint_of_qall KeyTag p hp q hq
  rw [← e] at ht
  exact message_not_keyTag s r ht

/-- Obligation (a), assembled: `key_sep` for `lostMu` from `lost`'s and the key tree's tag. -/
theorem key_sep_lostMu {Y : Type} (s : RiscvZkvm.Rv64.MachineState) (lost : OracleComp HashSpec Bool)
    (K : OracleComp HashSpec Y) (μOf : Y → Digest.Mark)
    (μ : Digest.Mark)
    (lostSep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (SaltWire.message s))
    (keyTag : QAll KeyTag K) :
    ∀ q ∈ footprint (liftM (lostMu lost K μOf μ) : OracleComp World Bool),
      q ∉ Set.range (SaltWire.message s) := by
  apply footprint_of_qall
  unfold lostMu
  exact qall_bind _ _ _ (qall_of_footprint _ lost lostSep) fun _ =>
    qall_bind _ _ _ (qall_notMsg_of_keyTag s K keyTag) fun _ => qall_pure _ _

/-- The same for the image's key tree, `K = Top.root S sk`, given the held scan's tag. -/
theorem key_sep_lostMu_root (S : Alias29.U2752.Top.Scan) (sk : SecretKey)
    (scanTag : ∀ ts, QAll KeyTag (S.run ts)) (s : RiscvZkvm.Rv64.MachineState)
    (lost : OracleComp HashSpec Bool)
    (μOf : _ → Digest.Mark) (μ : Digest.Mark)
    (lostSep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (SaltWire.message s)) :
    ∀ q ∈ footprint (liftM (lostMu lost (Alias29.U2752.Top.root S sk) μOf μ) :
        OracleComp World Bool), q ∉ Set.range (SaltWire.message s) :=
  key_sep_lostMu s lost _ μOf μ lostSep (qall_root S sk scanTag)

/-- Obligation (c): the run's footprint lies in the domain, by the definition of `signDomain`. -/
theorem covers_lostMu {Out Y : Type} (sk : SecretKey) (m : Message) (lost : OracleComp HashSpec Bool)
    (K : OracleComp HashSpec Y) (μOf : Y → Digest.Mark)
    (μ : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out)) :
    footprint (liftM (withKeyEvent (lostMu lost K μOf μ)
        (images2752.run .sign (sk,m))) : OracleComp World _) ⊆
      Uniform2752.GiveUp.signDomain images2752 sk m (lostMu lost K μOf μ) μ
        visit :=
  Finset.subset_union_right

#print axioms qall_of_footprint
#print axioms qall_notMsg_of_keyTag
#print axioms key_sep_lostMu
#print axioms key_sep_lostMu_root
#print axioms covers_lostMu
end Uniform2752.KeyTreeSep
