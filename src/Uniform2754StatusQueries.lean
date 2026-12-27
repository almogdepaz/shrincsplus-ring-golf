import Uniform2754StatusKey
import Uniform2754StatusRoot
import TopHashPacket
/-!
# Status §2.3, toward `htable`: query predicates and the HT3 hash words

`QAll P p`: every query of `p` satisfies `P` (`qall_pure`, `qall_hQuery`, `qall_bind`), and
`qall_avoids` turns it into `Avoids`. `keygen_avoids` is `keygen_const` with semantic inputs,
so the existential trees of the HT3 tail `SimRun`s can be used. `HT3Words.hash_outside`: an HT3
pair or tip query (`TopHash.packet (pairWords s | tipWords s)`) is outside L, A and M once the
frame header `TopHash.header s` carries a §2.3 header.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)


namespace Outer
namespace Joint
namespace Services
namespace StatusClasses
open _root_.Alias29.U2752 (KeyEvidence)

/-! ## Every query of a computation satisfies a predicate -/

/-- Every query that `p` can make satisfies `P`. -/
def QAll (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ v, next v) p

theorem qall_pure (P : Query → Prop) {α : Type} (a : α) : QAll P (pure a : OracleComp HashSpec α) :=
  trivial

theorem qall_hQuery (P : Query → Prop) {α : Type} (u : Query) (f : BitVec 256 → OracleComp HashSpec α)
    (hu : P u) (hf : ∀ v, QAll P (f v)) :
    QAll P (ShrincsGolfCandidate.S2795.Scheme.hQuery u >>= f) :=
  ⟨hu, hf⟩

theorem qall_bind (P : Query → Prop) {α β : Type} (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (hp : QAll P p) (hf : ∀ a, QAll P (f a)) : QAll P (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact hf a
  | query_bind q k ih =>
    change P q ∧ ∀ v, QAll P (k v) at hp
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

/-- Queries all off `Var` give `Avoids Var`. -/
theorem qall_avoids (Var : Query → Prop) {α : Type} (p : OracleComp HashSpec α)
    (hp : QAll (fun q => ¬ Var q) p) : Avoids Var p := by
  induction p using OracleComp.inductionOn with
  | pure a => intro _ _ _; rfl
  | query_bind q k ih =>
    change ¬ Var q ∧ ∀ v, QAll _ (k v) at hp
    intro h₁ h₂ agree
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    change evalWithAnswerFn h₁ (k (h₁ q)) = evalWithAnswerFn h₂ (k (h₂ q))
    rw [agree q hp.1]
    exact ih _ (hp.2 _) h₁ h₂ agree

/-- `keygen_const` with semantic inputs: the tree and every root call avoid `Var`. Any tree
with the same answers at every oracle can be used, so an existential tree from a `SimRun` is
enough once its `Avoids` is known. -/
theorem keygen_avoids {s : Submission} {A : Type} (ke : KeyEvidence s A) (sk : SecretKey)
    (Var : Query → Prop) (htree : Avoids Var (ke.plan.tree sk))
    (hroot : ∀ a, Avoids Var (ke.plan.root a)) :
    Avoids Var (_root_.Alias29.Contest.machinePrograms s .keygen sk) := by
  intro h₁ h₂ agree
  unfold _root_.Alias29.Contest.machinePrograms
  rw [evalWithAnswerFn_map, evalWithAnswerFn_map, ((ke.path sk).run ke.fits h₁).1,
    ((ke.path sk).run ke.fits h₂).1]
  simp only [htree h₁ h₂ agree]
  rw [hroot _ h₁ h₂ agree]

#print axioms qall_bind
#print axioms qall_avoids
#print axioms keygen_avoids

namespace HT3Words
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open _root_.Alias29.U2752.TopHash (tipHeader header pairWords tipWords)

/-- Word zero of an HT3 packet is its address modulo `2^64`. -/
theorem packet_word (w : ℕ → Word) : addr (_root_.Alias29.U2752.TopHash.packet w) % 2^64 = (w 0).toNat := by
  unfold _root_.Alias29.U2752.TopHash.packet
  exact addr_mkQuery_one le_rfl w

/-- The tip header agrees with the frame header in its low twelve bits. -/
theorem tipHeader_low (s : MachineState) : (tipHeader s).toNat % 4096 = (header s).toNat % 4096 := by
  have e : (tipHeader s).setWidth 12 = (header s).setWidth 12 := by
    ext i hi
    have h33 : i < 33 := by omega
    simp [tipHeader, BitVec.getElem_setWidth, h33,
      show i < 40 by omega, show i < 41 by omega, show i < 42 by omega]
  have := congrArg BitVec.toNat e
  simpa [BitVec.toNat_setWidth] using this

/-- An HT3 pair or tip query lies outside L, A and M when the frame header at `x4 + 32` has low
byte 1 or low twelve bits in {0, 256, 2304, 512, 2560}. -/
theorem hash_outside (s : MachineState) (q : Query)
    (hq : q = _root_.Alias29.U2752.TopHash.packet (pairWords s) ∨ q = _root_.Alias29.U2752.TopHash.packet (tipWords s))
    (hh : (header s).toNat % 256 = 1 ∨ (header s).toNat % 4096 = 0 ∨ (header s).toNat % 4096 = 256 ∨
      (header s).toNat % 4096 = 2304 ∨ (header s).toNat % 4096 = 512 ∨
      (header s).toNat % 4096 = 2560) :
    ¬ (IsLocal q ∨ SeedOrMsg q) := by
  have hw : addr q % 4096 = (header s).toNat % 4096 := by
    rcases hq with e | e <;> rw [e]
    · have := packet_word (pairWords s)
      simp only [pairWords] at this
      omega
    · have := packet_word (tipWords s)
      have t := tipHeader_low s
      simp only [tipWords] at this
      omega
  apply header_outside
  omega

#print axioms packet_word
#print axioms tipHeader_low
#print axioms hash_outside

end HT3Words

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

