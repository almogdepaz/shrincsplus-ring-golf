import HT3LaunchLazy1282752

/-! One additional HASH from both official prefixes. The miss
inserts the second pair at 128. The match fills the first slot at 521. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x z y t f : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i k j : Nat}

structure Advanced (m : Mode) (h : Hash) (s x z y t f : MachineState) (i k j : Nat) : Prop where
  prior : AfterAppend m h s x z y t i k
  run : Runs m h t f j (j+147) 1
  marks : ∀ q, Retained.Bank q → f.getMem q = t.getMem q
  result :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ ∃ v u b, j = 43 + scanSteps b 1 ∧
      Return256 m h s y v u ∧ Pair128 m s u t ∧
      Returned m h s u t b f draw128 refilledWrites 1 16 0 ∧
      (word f (addr 128) 4).toNat = 0x3c3070) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ k = 212 ∧ j = 111 ∧
      ∃ u, Steps m.image t 39 39 u ∧ Crossed m s t u (addr 520 :: upperWrites) 260 0x4bc690 ∧
        Runs m h u f 72 219 1 ∧ Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8 ∧
        Waiting f 260 0x4bc690 0 ∧ Waiting f 32 0x321030 (label y 0x321030))

theorem advance (a : AfterAppend m h s x z y t i k) (r : Loaded m h seed ra sp s) :
    ∃ f j, Advanced m h s x z y t f i k j := by
  rcases a.outcome with ⟨miss,v,u,_,back,pair⟩ | ⟨hit,eq,_,_,tip,pending⟩
  · obtain ⟨b,f,out,run,last,marks⟩ := emit128 back pair r
    exact ⟨f,_,a,LeafAll.price_eq run rfl (by omega) rfl,marks,.inl ⟨miss,v,u,b,rfl,back,pair,out,last⟩⟩
  have ready : canCross (addr 520 :: upperWrites) 260 := by
    unfold canCross openRow untouched
    decide +kernel
  have right : tipAt (rightWrites upperWrites 260) 521 0x4bc7f8 := by
    unfold tipAt emptyAt slotOK Fits untouched
    decide +kernel
  obtain ⟨u,steps,cross⟩ := tip.toBuilt.cross (j := 260) r tip.record.zero ready
  obtain ⟨f,run,last⟩ := run_tip cross.next r right
  have keep := cross.preserves (by decide) 0x4bc7f8
  have wait := pending.move keep (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide)
  refine ⟨f,111,a,LeafAll.join (LeafAll.steps steps) run,
    fun q bank => (last.preserved.marks q bank).trans (keep.marks q bank),
    .inr ⟨hit,eq,rfl,u,steps,cross,run,last,cross.pending.move last.preserved ?_,
      wait.move last.preserved ?_⟩⟩
  all_goals
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide

theorem Advanced.cost (b : Advanced m h s x z y t f i k j) :
    (j = 52 ∨ j = 54 ∨ j = 55 ∨ j = 111) ∧ k+j ≤ 354 := by
  have bound := b.prior.cost
  rcases b.result with ⟨_,_,_,_,price,_,_,out,_⟩ | ⟨_,_,_,_⟩
  · have scan := out.append.cost
    omega
  · omega

theorem keygen (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ u x z y t f p q i k j,
      Runs .keygen h s f (p+k+j) (q+(k+294)+(j+147)) 380740 ∧
      p+k+j ≤ 29278128 ∧ q+(k+294)+(j+147) ≤ 87100656 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) u ∧
      Runs .keygen h s z p q 380737 ∧ Advanced .keygen h u x z y t f i k j := by
  obtain ⟨u,x,z,y,t,p,q,i,k,front,hi,hj,_,_,r,path,a⟩ := keygen_after_append64 sg vf sk h
  obtain ⟨f,j,b⟩ := advance a r
  have upper := b.cost.2
  exact ⟨u,x,z,y,t,f,p,q,i,k,j,LeafAll.join front b.run,by omega,by omega,r,path,b⟩

theorem signer (kg vf : Image) (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState (submission kg Signer.image vf) .sign (sk,msg)
    ∃ u x z y t f p q i k j,
      Runs .sign h s f (p+k+j) (q+(k+294)+(j+147)) 380740 ∧
      p+k+j ≤ 31228120 ∧ q+(k+294)+(j+147) ≤ 89051884 ∧
      First sk h u ∧ Runs .sign h s z p q 380737 ∧ Advanced .sign h u x z y t f i k j ∧
      Retained.Range h s f 0 389340 (p+k+j) := by
  obtain ⟨u,x,z,y,t,p,q,i,k,front,hi,hj,_,_,r,path,a,marks⟩ := signer_after_append64 kg vf sk msg h
  obtain ⟨f,j,b⟩ := advance a r
  have upper := b.cost.2
  exact ⟨u,x,z,y,t,f,p,q,i,k,j,LeafAll.join front b.run,by omega,by omega,r,path,b,
    marks.trans (Retained.skip ⟨_,1,b.run⟩ marks.bound b.marks)⟩

#print axioms keygen
#print axioms signer
#print axioms advance
#print axioms Advanced.cost
end Alias29.U2752.HT3.Launch.Group.Lazy
