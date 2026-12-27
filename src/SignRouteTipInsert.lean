import LowerLeafSibling
import TopSeekOne

/-! Store the reduced sibling, scan its empty list and advance END.
Both tips now have one entry and their labels agree. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m : MachineState} {h : Hash}

def rightSlot (l : Layer) := lists l (cut l + 1)

theorem right_span (l : Layer) :
    0xc0000 ≤ (rightSlot l).toNat ∧ (rightSlot l).toNat + 32 ≤ 0x800000 ∧
      (rightSlot l).toNat % 8 = 0 := by
  have span := LowerFrames.list_span (l := l) (j := cut l + 1) (by cases l <;> decide)
  exact ⟨span.1,(first_slots l).2,span.2.2⟩

/-- The first insertion updated its own END and the parent's STEP.
The other frame words still come from the original installation. -/
theorem TwoTips.heap (d : TwoTips h l r u s t z v y) (q : Word)
    (lo : 0x92000 ≤ q.toNat) (hi : q.toNat < 0xc0000)
    (node : q ≠ addr (cut l)) (state : q ≠ parentPtr l + 24) :
    y.getMem q = s.getMem q :=
  (d.sibling.frame.mem _ (.inr (by omega))).trans ((d.next.mem _ state).trans
    ((d.saved.mem _ node (.inl (lt_of_lt_of_le hi (head_span l).1))).trans
      (d.first.mem _ (.inr (by omega)))))

/-- Reading START, END, the parent pointer and its modulus suffices
to certify the first destination in an installed node. -/
structure EmptyFrame (l : Layer) (j : Nat) (y : MachineState) : Prop where
  dest : TopHash.slot y = lists l j
  start : TopHash.start y = lists l j
  parent : TopHash.parent y = addr (j/2)
  modulus : TopHash.modulus y =
    ((LowerFrames.w (LowerFrames.modulus l (j/2))).truncate 32).zeroExtend 64
  space : TopHash.Space y

theorem emptyFrame (init : Initial l r u s) {j : Nat} (lo : 2 ≤ j) (hi : j < LowerFrames.count l)
    (ptr : y.getReg .x4 = addr j)
    (parentAddr : ((((LowerFrames.w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32).zeroExtend 64 =
      addr (j/2))
    (read : ∀ q, q = addr j ∨ q = addr j + 16 ∨ q = addr (j/2) + 8 → y.getMem q = s.getMem q) :
    EmptyFrame l j y := by
  have size := LowerFrames.count_le l
  have f := init.ready.read j (by omega) hi
  have p := init.ready.read (j/2) (by omega) (by omega)
  have rd := TopSeek.word_eq_getWord32 (p := addr j)
    (LowerFrames.aligned (by omega : j < 1984) rfl) s
  have rp := TopSeek.word_eq_getWord32 (p := addr (j/2))
    (LowerFrames.aligned (by omega : j/2 < 1984) rfl) s
  have par : TopHash.parent y = addr (j/2) := by
    rw [TopHash.parent,ptr,read _ (.inr (.inl rfl))]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) f.parent).trans ?_)
    exact parentAddr
  obtain ⟨lower,upper,aligned⟩ := LowerFrames.list_span hi.le
  have narrow : ((lists l j).truncate 32).zeroExtend 64 = lists l j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  have dest : TopHash.slot y = lists l j := by
    rw [TopHash.slot,ptr,read _ (.inl rfl)]
    have eq := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) f.finish).trans narrow)
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  refine ⟨dest,?_,par,?_,?_⟩
  · rw [TopHash.start,ptr,read _ (.inl rfl)]
    have eq := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) f.start).trans narrow)
    rw [word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  · rw [TopHash.modulus,par,read _ (.inr (.inr rfl))]
    exact (rp 12).trans (congrArg (BitVec.zeroExtend 64) p.modulus)
  · have node (i : Nat) (bound : i < 1984) :
        TopHash.Span (addr i) 64 ∧ (addr i).toNat + 64 ≤ (lists l j).toNat := by
      have := LowerFrames.addr_nat bound.le
      unfold LowerFrames.base at this
      refine ⟨⟨by omega,?_,by omega⟩,by omega⟩
      unfold MEMORY_BYTES
      omega
    have a := node j (by omega)
    have b := node (j/2) (by omega)
    constructor
    · rw [ptr]; exact a.1
    · rw [par]; exact b.1
    · rw [dest]; exact ⟨by omega,le_trans (Nat.add_le_add_right upper 32) (by decide),aligned⟩
    · rw [ptr,dest]; exact a.2
    · rw [par,dest]; exact b.2

theorem TwoTips.vacant (d : TwoTips h l r u s t z v y) :
    Vacant l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y ∧
    TopHash.parent y = parentPtr l := by
  have empty : EmptyFrame l (cut l + 1) y := by
    apply emptyFrame d.init (by cases l <;> decide) (by cases l <;> decide) d.sibling.node (by cases l <;> rfl)
    rintro _ (rfl|rfl|rfl) <;> apply d.heap <;> cases l <;> decide
  refine ⟨⟨d.sibling.parsed,d.sibling.nonce,d.sibling.node,d.sibling.batch,
    empty.dest,empty.start,empty.modulus.trans ?_,empty.space⟩,empty.parent.trans ?_⟩
  all_goals cases l <;> rfl

structure SiblingSaved (h : Hash) (l : Layer) (u y x : MachineState) : Prop
    extends SavedAt l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y x where
  node : x.getReg .x4 = siblingPtr l
  mode : x.getReg .x7 = 0
  parent : field x 20 = parentPtr l
  step : word x (parentPtr l) 24 = 1
  left : first x (addr (cut l)) = headSlot l
  label : x.getMem (headSlot l + 24) = 0

theorem keep_left (save : SavedAt l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y x)
    (d : Word) (hd : d.toNat < 32) : x.getMem (headSlot l + d) = y.getMem (headSlot l + d) := by
  have gap : (headSlot l).toNat + 32 ≤ (rightSlot l).toNat := (first_slots l).1
  have lo := (head_span l).1
  have hi := (head_span l).2.1
  have bound : (headSlot l + d).toNat = (headSlot l).toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have below : (siblingPtr l).toNat < 0xc0000 := by cases l <;> decide
  exact save.mem _ (by intro eq; rw [eq] at bound; omega) (.inl (by omega))

theorem TwoTips.insert (d : TwoTips h l r u s t z v y) :
    ∃ x k, Steps image y k (k+15) x ∧ k ≤ 23 ∧ SiblingSaved h l u y x := by
  obtain ⟨data,parent⟩ := d.vacant
  obtain ⟨x,k,path,bound,save⟩ := data.save
  have node := (save.regs .x4 (by decide)).trans d.sibling.node
  have read (q : Word) (ne : q ≠ siblingPtr l) (lo : q.toNat < 0xc0000) :=
    save.mem q ne (.inl (lt_of_lt_of_le lo (right_span l).1))
  refine ⟨x,k,path,bound,save,node,(save.regs _ (by decide)).trans d.sibling.batch,?_,?_,?_,?_⟩
  · rw [field,node,word,read _ (by cases l <;> decide) (by cases l <;> decide)]
    rw [TopHash.parent,d.sibling.node] at parent
    exact parent
  · rw [word,read _ (by cases l <;> decide) (by cases l <;> decide)]
    exact d.sibling.step
  · rw [TopSeek.first,read _ (by cases l <;> decide) (by cases l <;> decide),
      d.sibling.frame.mem _ (by cases l <;> decide),d.next.mem _ (by cases l <;> decide)]
    exact d.saved.start
  · exact (keep_left save _ (by decide)).trans d.record.2.2.2

theorem SiblingSaved.match_pair (save : SiblingSaved h l u y x) :
    ∃ m, Steps image x 25 25 m ∧ m.pc = loc (seekPC l) (matched l) ∧
      TopSeek.AfterOne (parentPtr l) (headSlot l) (rightSlot l) x m := by
  have left : x.getReg .x4 ^^^ 64 = addr (cut l) := by rw [save.node]; cases l <;> rfl
  apply (LowerFrames.site l).shared.one_draw (LowerFrames.site l).matched save.pc save.mode
    save.parent save.step
  · rw [save.node]; unfold TopSeek.Span; cases l <;> decide
  · unfold TopSeek.Span; cases l <;> decide
  · rw [left]; unfold TopSeek.Span; cases l <;> decide
  · rw [left]; exact save.left
  · rw [save.node]; exact save.start
  · exact ⟨(head_span l).2.2,(first_slots l).1.trans
      (le_trans (LowerFrames.list_span (by cases l <;> decide)).2.1 (by decide))⟩
  · exact ⟨(right_span l).2.2,(right_span l).2.1.trans (by decide)⟩
  · change (extractWord32 (x.getMem (rightSlot l + 24)) 0).zeroExtend 64 =
      (extractWord32 (x.getMem (headSlot l + 24)) 0).zeroExtend 64
    rw [save.flags,save.label]

#print axioms TwoTips.vacant
#print axioms TwoTips.insert
#print axioms SiblingSaved.match_pair
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
