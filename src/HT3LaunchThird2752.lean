import HT3LaunchDown2752

/-! Read the installed frame of leaf two after the return from
the first matched pair. The third tip starts at nonce zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

/-- From the first seek on frame 256 to the first seek on frame 514,
the changes in this interval affect two END fields and two cursors. -/
def thirdSafe (q : Word) : Prop :=
  0x80000 ≤ q.toNat ∧ q.toNat < 0xb2010 ∧
  q ≠ addr 513 ∧ q ≠ addr 256 ∧ q ≠ addr 256 + 24 ∧ q ≠ addr 128 + 24

structure ThirdSeek (m : Mode) (h : Hash) (s v : MachineState) : Prop
    extends NextTip m h s v where
  stack : v.getReg .x2 = s.getReg .x2
  tree : v.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q, thirdSafe q → v.getMem q = s.getMem q
  regs : ∀ r ∈ FirstEntry.persistent, v.getReg r = s.getReg r

theorem Loaded.third_seek_label (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ SavedDraw v ∧
      label v 0x4bbcb8 = 0 ∧ ThirdSeek m h s v := by
  obtain ⟨t,k,path,hk,insert,frame,before,saved,zero⟩ := r.first_insert_label
  obtain ⟨u,up,asc,after⟩ := insert.up_frame frame r.parent_fields
  obtain ⟨v,down,tip,kept⟩ := asc.next_tip_frame r.branch_fields
  refine ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps (up.trans down)))
    (by omega) (by omega) rfl,hk,saved.move ?_,?_,tip,
    (kept.regs _ (by decide)).trans ((after.regs _ (by decide)).trans before.stack),
    (congrFun kept.mem _).trans ((after.keep _ (by decide)).trans before.tree),?_,?_⟩
  · intro p hp
    refine (congrFun kept.mem p).trans (after.keep p ?_)
    rintro rfl
    exact absurd hp (by decide)
  · rw [label,word,MachineState.getMem,kept.mem]
    change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = _
    rw [after.keep _ (by decide)]; exact zero
  · rintro p ⟨lo,hi,a,b,c,d⟩
    exact (congrFun kept.mem p).trans ((after.keep p d).trans (before.mem p lo hi a b c))
  · intro reg hr
    refine Eq.trans ?_ (frame.regs reg hr)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans (after.regs _ (by decide))

theorem Loaded.third_seek_saved (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ SavedDraw v ∧ ThirdSeek m h s v := by
  obtain ⟨v,k,path,hk,d,_,tip⟩ := r.third_seek_label
  exact ⟨v,k,path,hk,d,tip⟩

theorem Loaded.third_seek (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ ThirdSeek m h s v := by
  obtain ⟨v,k,path,hk,_,tip⟩ := r.third_seek_saved
  exact ⟨v,k,path,hk,tip⟩

/-- The first left tip also wrote END in frame 512, before the
start of the segment covered by thirdSafe. -/
def installedWord (p : Word) : Prop :=
  0x92040 ≤ p.toNat ∧ p.toNat < 0x9ee00 ∧ p ≠ addr 512 ∧ thirdSafe p

theorem ThirdSeek.installed (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    TopHash.Ports v ∧ ∃ x y, Frames.Heap 823 x y ∧
      ∀ p, installedWord p → v.getMem p = y.getMem p := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨x,y,heap,mem⟩ := record.snapshot.init
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : v.getReg i = u.getReg i :=
    (a.regs i hi).trans (par.retained i hi)
  have port := record.snapshot.ports
  refine ⟨⟨(reg _ (by decide)).trans port.mode,(reg _ (by decide)).trans port.src,
    (reg _ (by decide)).trans port.bytes,(reg _ (by decide)).trans port.dst,
    (reg _ (by decide)).trans port.radix⟩,x,y,heap,?_⟩
  rintro p ⟨lo,hi,left,safe⟩
  exact (a.keep p safe).trans ((par.keep p left safe.2.2.2.2.1).trans (mem p lo hi))

structure ThirdTip (m : Mode) (v t : MachineState) : Prop where
  pc : t.pc = rightPC m
  frame : t.getReg .x4 = addr 514
  triple : TopHash.triple t = 0x80090
  header : TopHash.header t = 0x23100
  nonce : TopHash.nonce t = 0
  parent : TopHash.parent t = addr 257
  start : TopHash.start t = 0x4bbe20
  slot : TopHash.slot t = 0x4bbe20
  modulus : TopHash.modulus t = divisor 1
  ready : TopHash.TipReady t
  space : TopHash.Space t
  kept : Kept v t

theorem ThirdSeek.tip (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    ∃ t, Steps m.image v 6 6 t ∧ ThirdTip m v t := by
  obtain ⟨ports,x,y,heap,keep⟩ := a.installed r
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word v (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe]
  have leaf := heap.readback 514 (by decide) (by decide)
  have par := heap.readback 257 (by decide) (by decide)
  have get (i : Nat) := rd 514 i (by decide)
  have left : word v (addr 514) 16 = 0 :=
    (get 16 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.left)
  have room : (word v (addr 514) 4).ult (word v (addr 514) 8) = true := by
    rw [get 4 (by unfold installedWord thirdSafe; decide),
      get 8 (by unfold installedWord thirdSafe; decide)]
    rw (config := { transparency := .default }) [leaf.finish,leaf.limit]
    decide +kernel
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have hf : root v = false := by rw [root,a.frame,a.ref]; decide
  have free : TopSeek.full v = false := by
    rw [TopSeek.full,field,field,a.frame,room]
    rfl
  obtain ⟨t,run,pc,pos,k⟩ := TopSeek.seek code a.pc (by rw [a.frame]; unfold Span; decide)
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run pc
  rw [TopSeek.tip,field,a.frame,left] at pc
  have ptr := pos.trans a.frame
  have same (p : Word) : t.getMem p = v.getMem p := congrFun k.mem p
  have list : ((Frames.lists 514).truncate 32).zeroExtend 64 = 0x4bbe20 := by decide +kernel
  have triple : TopHash.triple t = 0x80090 := by
    rw [TopHash.triple,ptr,same]
    exact (get 40 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (leaf.triple (by decide)))
  have parent : TopHash.parent t = addr 257 := by
    rw [TopHash.parent,ptr,same]
    exact (get 20 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.parent)
  have slot : TopHash.slot t = 0x4bbe20 := by
    rw [TopHash.slot,ptr,same]
    exact (get 4 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.finish).trans list)
  have start : TopHash.start t = 0x4bbe20 := by
    rw [TopHash.start,ptr,same]
    exact (get 0 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.start).trans list)
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [ptr]; constructor <;> decide
  have ready : TopHash.TipReady t := by
    refine ⟨⟨(k.regs _ (by decide)).trans ports.mode,(k.regs _ (by decide)).trans ports.src,
      (k.regs _ (by decide)).trans ports.bytes,(k.regs _ (by decide)).trans ports.dst,
      (k.regs _ (by decide)).trans ports.radix⟩,node,?_⟩
    rw [triple]; constructor <;> decide
  refine ⟨t,run,pc.trans (by cases m <;> rfl),ptr,triple,?_,?_,parent,start,slot,?_,ready,
    ⟨node,?_,?_,?_,?_⟩,k⟩
  · rw [TopHash.header,ptr,same,keep _ (by unfold installedWord thirdSafe; decide)]
    exact leaf.header
  · change (TopHash.slot t - TopHash.start t) >>> (5 : Nat) = 0
    rw [slot,start,BitVec.sub_self]
    rfl
  · rw [TopHash.modulus,parent,same]
    exact (rd 257 12 (by decide) (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [ptr,slot]; decide
  · rw [parent,slot]; decide

#print axioms Loaded.third_seek_label
#print axioms Loaded.third_seek_saved
#print axioms Loaded.third_seek
#print axioms ThirdSeek.installed
#print axioms ThirdSeek.tip
end Alias29.U2752.HT3.Launch
