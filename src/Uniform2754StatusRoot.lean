import Uniform2754StatusHeaders
import Alias29PkQueries
/-!
# Status §2.3: the actual root calls avoid L, A and M

`root_outside`: every query of `Alias29.Images.Pk.root p` (the root plan of
`TopReturn2752.keygen_local`) lies outside `IsLocal` and `SeedOrMsg`. This is `hroot` of
`keygen_const` for that plan. The tree half (`htable`) still needs the HT3 tree model.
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

/-! ## The root plan `Pk.root` reads only the three root headers -/

theorem fp_hQuery_bind' {β : Type} (u : Query) (f : BitVec 256 → OracleComp HashSpec β) (q : Query) :
    q ∈ _root_.Alias29.Contest.footprint
        (liftM (ShrincsGolfCandidate.S2795.Scheme.hQuery u >>= f) : OracleComp World β) ↔
      q = u ∨ ∃ v, q ∈ _root_.Alias29.Contest.footprint (liftM (f v) : OracleComp World β) := by
  rw [liftM_bind]
  change q ∈ _root_.Alias29.Contest.footprint
    ((liftM (World.query (.inr u)) : OracleComp World _) >>= _) ↔ _
  rw [_root_.Alias29.Contest.mem_footprint_query_inr]
  first | done | exact Iff.rfl

theorem fp_root (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node)
    (q : Query) (hq : q ∈ _root_.Alias29.Contest.footprint
      (liftM (_root_.Alias29.Images.Pk.root p) : OracleComp World _)) :
    q = _root_.Alias29.Images.Pk.merge p ∨ (∃ a, q = _root_.Alias29.Images.Pk.repeatQ 0 a) ∨
      ∃ b, q = _root_.Alias29.Images.Pk.repeatQ 1 b := by
  unfold _root_.Alias29.Images.Pk.root at hq
  rw [fp_hQuery_bind'] at hq
  rcases hq with e | ⟨a, ha⟩
  · exact Or.inl e
  unfold _root_.Alias29.Images.Pk.repeats at ha
  rw [fp_hQuery_bind'] at ha
  rcases ha with e | ⟨b, hb⟩
  · exact Or.inr (Or.inl ⟨a, e⟩)
  rw [fp_hQuery_bind'] at hb
  rcases hb with e | ⟨c, hc⟩
  · exact Or.inr (Or.inr ⟨b, e⟩)
  simp at hc

/-- Word zero of a one-block `mkQuery` is its address modulo `2^64`. -/
theorem addr_mkQuery_one (hb : 1 ≤ 1) (w : ℕ → BitVec 64) :
    addr (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 hb w) % 2^64 = (w 0).toNat := by
  have hw := ShrincsGolfCandidate.S2795.Wire.query_word 1 hb w (j := 0) (by decide)
  unfold ShrincsGolfCandidate.S2795.Wire.unpackWord at hw
  have ht := congrArg BitVec.toNat hw
  first
    | rw [BitVec.extractLsb'_toNat] at ht
    | rw [BitVec.toNat_extractLsb'] at ht
  rw [Nat.mul_zero, Nat.shiftRight_zero] at ht
  unfold addr
  have h0 : (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 hb w).1 = 0 := rfl
  rw [if_pos h0]
  exact ht

theorem merge_word (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node) :
    addr (_root_.Alias29.Images.Pk.merge p) % 2^64 = 0x80003200 := by
  unfold _root_.Alias29.Images.Pk.merge
  rw [addr_mkQuery_one]
  rfl

theorem repeat_word0 (a : BitVec 256) :
    addr (_root_.Alias29.Images.Pk.repeatQ 0 a) % 2^64 = 0x80003a00 := by
  unfold _root_.Alias29.Images.Pk.repeatQ
  rw [addr_mkQuery_one]
  rfl

theorem repeat_word1 (a : BitVec 256) :
    addr (_root_.Alias29.Images.Pk.repeatQ 1 a) % 2^64 = 0x280003a00 := by
  unfold _root_.Alias29.Images.Pk.repeatQ
  rw [addr_mkQuery_one]
  rfl

set_option maxRecDepth 200000 in
/-- `hroot` of `keygen_const` for the actual root plan, with `V = SeedOrMsg`. -/
theorem root_outside (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node)
    (q : Query) (hq : q ∈ _root_.Alias29.Contest.footprint
      (liftM (_root_.Alias29.Images.Pk.root p) : OracleComp World _)) :
    ¬ (IsLocal q ∨ SeedOrMsg q) := by
  unfold _root_.Alias29.Images.Pk.root at hq
  rw [fp_hQuery_bind'] at hq
  rcases hq with e | ⟨a, ha⟩
  · rw [e]; exact root_headers _ (Or.inl (merge_word p))
  unfold _root_.Alias29.Images.Pk.repeats at ha
  rw [fp_hQuery_bind'] at ha
  rcases ha with e | ⟨b, hb⟩
  · rw [e]; exact root_headers _ (Or.inr (Or.inl (repeat_word0 a)))
  rw [fp_hQuery_bind'] at hb
  rcases hb with e | ⟨c, hc⟩
  · rw [e]; exact root_headers _ (Or.inr (Or.inr (repeat_word1 b)))
  simp at hc

#print axioms fp_root
#print axioms addr_mkQuery_one
#print axioms root_outside

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
