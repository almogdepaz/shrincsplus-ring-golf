import SignSaltPath
import SignOwnerScanOutput

/-! Preserve the paid salt through the last owner child, partner scans
and callbacks, including the winning pair's view of scan-entry memory. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (Header)
open Attached.Route (SameSalt SaltRecords)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

variable {start s t u old d entry : MachineState} {h : Tree} {q : Hash}
  {p : Place} {a : BitVec 256} {k n b : Nat}
  {g : HT3.Loop.Layout} {parent m r : Nat}

theorem Retains.salt (keep : Retains s t) : SameSalt s t :=
  ⟨keep _ (by decide),keep _ (by decide)⟩

def Retains.salted (keep : Retains s t) (f : SaltRecords p a old d s) :
    SaltRecords p a old d t :=
  ⟨keep.records f.toRecords,f.salt.trans keep.salt⟩

theorem Winner.salt (w : Winner h q s u t k) (same : SameSalt d s) :
    SameSalt d u ∧ SameSalt d (withPair s u) ∧ SameSalt d t := by
  have pre := same.trans w.kept.retains.salt
  refine ⟨pre,same.trans (Retains.withPair s u).salt,pre.trans ?_⟩
  constructor <;> exact w.done.frame _ (by unfold Callback.Away OwnerOffer.Outside; decide) (by decide)

/-- The winner uses the nonce of the admitted digest. The preceding
offers may have used any number of credits. -/
theorem Winner.issued (w : Winner h q s u t k) (f : SaltRecords p a old d start)
    (keep : Retains start s) (hit : AttachedEntry entry q old d n b a p) :
    let x := Uniform2752.Loop.nonce (Uniform2752.Loop.baseOf entry q) (2^25) n
    u.getMem 0x70000 = BitVec.ofNat 64 x.val ∧
      u.getMem 0x70008 = BitVec.ofNat 64 (x.val / 2^64) :=
  (w.salt (f.salt.trans keep.salt)).1.read hit

/-- From the last child to the output of the very same winning
callback. The two copies of Outputs describe the offer state and the
scan-entry memory with the two winning pointers installed. -/
theorem Last.to_salt_output (last : Last h g parent m r start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : SaltRecords p a old d start) (header : Header start) (hash : Hash) :
    ∃ s t ins offers, Run hash start s ins ∧ Pass h hash s t offers ∧
      Run hash start t (ins+offers) ∧ ins ≤ g.cap ∧
      (count t).toNat + offers = (count start).toNat ∧ Retains start t ∧ SameSalt d t ∧
      (Callback.Back h t 0 ∨ Callback.Back h t 4 ∨
        ∃ u k, offers = k+1 ∧ ∃ win : Winner h hash s u t k,
          ∃ keep : Retains start s, SameSalt d u ∧ SameSalt d (withPair s u) ∧
            Outputs ((keep.trans win.kept.retains).records f.toRecords) hash start t (ins+offers) ∧
            Outputs ((keep.trans (Retains.withPair s u)).records f.toRecords)
              hash start t (ins+offers)) := by
  obtain ⟨s,t,ins,offers,pre,pass,run,bound,debit,hold,out⟩ :=
    last.to_output ctrl caller f.toRecords header hash
  refine ⟨s,t,ins,offers,pre,pass,run,bound,debit,hold,f.salt.trans hold.salt,?_⟩
  rcases out with miss|stop|⟨u,k,eq,win,keep,actual,prior⟩
  · exact .inl miss
  · exact .inr (.inl stop)
  obtain ⟨here,before,_⟩ := win.salt (f.salt.trans keep.salt)
  exact .inr (.inr ⟨u,k,eq,win,keep,here,before,actual,prior⟩)

#print axioms Retains.salted
#print axioms Winner.salt
#print axioms Winner.issued
#print axioms Last.to_salt_output
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
