import SignRoutePrefixData

/-! Run seek, join and the optional batch length test. The completed
lengths are read from frames 4 and 5 in either order. A saved cursor
bypasses the test and resumes the current row. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : MachineState} {h : Hash} {x : Word} {n : Nat}
open Uniform2752.Digest (Place)
open TopBatch (survivors Items word_read)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)

variable {g : HT3.Loop.Layout} {p : Place} {l : Layer} {a b i j k m r c : Nat}
variable {xs ys : List Nat} {vs : Items}
open TopBatch (read Valid)
open HT3.Loop (field)

variable {v : Counts l}

structure RowInfo (t : MachineState) (r : Reg) (a n : Nat) : Prop where
  span : TopSeek.Span (t.getReg r) 64
  first : TopSeek.startAt t r = w a
  last : TopSeek.complete t r = w (a+32*n)

theorem RowInfo.move {r : Reg} (q : RowInfo s r a n) (mem : t.mem = s.mem)
    (reg : t.getReg r = s.getReg r) : RowInfo t r a n := by
  refine ⟨reg.symm ▸ q.span,?_,?_⟩
  · rw [TopSeek.startAt,reg,TopSeek.first,MachineState.getMem,mem]; exact q.first
  · rw [TopSeek.complete,reg,TopSeek.word,MachineState.getMem,mem]; exact q.last

private theorem Rows.info4 {r : Reg} (q : Rows v s) (reg : s.getReg r = 0x92100) :
    RowInfo s r (base4 l) v.first := by
  refine ⟨by rw [reg]; unfold TopSeek.Span; decide,?_,?_⟩
  · rw [TopSeek.startAt,reg,TopSeek.first_eq]
    exact (field s 0x92100 (by decide) (by decide) 0).trans (congrArg w q.baseL)
  · rw [TopSeek.complete,reg]
    exact (field s 0x92100 (by decide) (by decide) 44).trans (congrArg w q.fullL)

private theorem Rows.info5 {r : Reg} (q : Rows v s) (reg : s.getReg r = 0x92140) :
    RowInfo s r (base5 l) v.second := by
  refine ⟨by rw [reg]; unfold TopSeek.Span; decide,?_,?_⟩
  · rw [TopSeek.startAt,reg,TopSeek.first_eq]
    exact (field s 0x92140 (by decide) (by decide) 0).trans (congrArg w q.baseR)
  · rw [TopSeek.complete,reg]
    exact (field s 0x92140 (by decide) (by decide) 44).trans (congrArg w q.fullR)

structure Oriented (v : Counts l) (i : Nat) (s : MachineState) (a j k : Nat) : Prop where
  other : RowInfo s .x8 (partner l i) j
  draw : RowInfo s .x9 a k
  dest : a = base4 l ∨ a = base5 l
  lsize : j ≤ grand l
  rsize : k ≤ grand l
  total : j+k = v.total

theorem Oriented.move (q : Oriented v i s a j k) (e : TopSeek.Row s t) :
    Oriented v i t a j k :=
  ⟨q.other.move e.mem e.other,q.draw.move e.mem e.draw,q.dest,q.lsize,q.rsize,q.total⟩

theorem Oriented.count (q : Oriented v i s a j k) :
    TopSeek.total s = w v.total := by
  have add (x y : Nat) : w (x+y) = w y + w x := by rw [Nat.add_comm]; exact (bv_ofNat_add _ _).symm
  rw [TopSeek.total,q.other.last,q.other.first,q.draw.last,q.draw.first,
    add (partner l i),BitVec.add_sub_cancel,add a,
    ← BitVec.add_assoc,BitVec.add_sub_cancel,show w (32*j)+w (32*k) = w (32*j+32*k) from bv_ofNat_add _ _,
    ← Nat.mul_add,q.total]
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,small (by have := v.short; omega),
    small (by have := v.short; omega),Nat.shiftRight_eq_div_pow]
  omega

structure Draw (v : Counts l) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = loc (seekPC l) 24
  mode : s.getReg .x7 = 1
  step : s.getReg .x13 = w i
  side : s.getReg .x14 = bit i
  live : i < v.total
  info : ∃ a j k, Oriented v i s a j k
  pos : ∃ r ≤ grand l, s.getReg .x16 = w (partner l i+32*r)

private theorem oriented (q : Rows v t) (f : TopSeek.Children s t)
    (kids : TopSeek.field s 16 = 0x92100) (step : TopSeek.field s 24 = w i) :
    ∃ a j k, Oriented v i t a j k := by
  have d := f.drawn
  have p := f.partner
  rw [TopSeek.draw,kids,step,TopSeek.offset,← show bit i = TopSeek.side (w i) from rfl] at d
  rw [TopSeek.other,kids,step,TopSeek.offset,← show bit i = TopSeek.side (w i) from rfl] at p
  rcases bits i with eq|eq <;> rw [eq] at d p
  · refine ⟨base4 l,v.second,v.first,?_,q.info4 d,.inl rfl,v.limit5,v.limit4,Nat.add_comm _ _⟩
    rw [partner,if_pos eq]
    exact q.info5 p
  · refine ⟨base5 l,v.first,v.second,?_,q.info5 d,.inr rfl,v.limit4,v.limit5,rfl⟩
    rw [partner,if_neg (by rw [eq]; decide)]
    exact q.info4 p

private theorem State.join (q : State v xs s n i) (room : n < cap l) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc (seekPC l) 6 ∧ TopSeek.Kept s t ∧
      t.getReg .x4 = 0x92080 := by
  have root : TopSeek.root s = false := by rw [TopSeek.root,q.cursor,q.root]; decide
  have room' : TopSeek.full s = false := by
    have := bounds l
    rw [TopSeek.full,TopSeek.field,TopSeek.field,q.cursor]
    change (!(TopCombine.read s (w (0x92080+4))).ult
      (TopCombine.read s (w (0x92080+8)))) = false
    rw [word_read,word_read,q.stored,q.fixed.leftLimit,BitVec.ult,small (by omega),
      small (by omega),decide_eq_true (by omega)]
    rfl
  have tip : TopSeek.tip s = false := by
    rw [TopSeek.tip,TopSeek.field,q.cursor]
    change (TopCombine.read s (w (0x92080+16)) == 0) = false
    rw [word_read,q.rows.kids]
    rfl
  obtain ⟨t,e,pc,cur,keep⟩ := (LowerFrames.site l).seek q.pc
    (by rw [q.cursor]; unfold TopSeek.Span; decide)
  simp only [TopSeek.seekCost,LowerSeek.seekPC,root,room',tip,Bool.false_eq_true,
    if_false] at e pc
  exact ⟨t,e,pc,keep,cur.trans q.cursor⟩

theorem State.draw (q : State v xs s n i) (room : n < cap l) :
    ∃ t k, Steps image s k k t ∧ k ≤ 26 ∧ TopSeek.Kept s t ∧ t.getReg .x4 = 0x92080 ∧
      ((i ≥ v.total ∧ t.pc = fullPC l) ∨ Draw v i t) := by
  obtain ⟨r,e,pc,keep,cur⟩ := q.join room
  have rd (d : Nat) : TopSeek.field r d = w (read s (0x92080+d)) := by
    rw [TopSeek.field,cur,← TopBatch.read_congr keep.mem]
    exact field _ _ (by decide) (by decide) _
  have kids : TopSeek.field r 16 = 0x92100 := by rw [rd,q.rows.kids]; rfl
  have step : TopSeek.field r 24 = w i := by rw [rd,q.step]
  have batch : TopSeek.batch r = true := by
    rw [TopSeek.batch,keep.regs _ (by decide),q.mode]; rfl
  obtain ⟨t,f,d,ch⟩ := (LowerFrames.site l).shared.join pc
    (by rw [cur]; unfold TopSeek.Span; decide)
  have st := ch.step.trans step
  have side : t.getReg .x14 = bit i := by rw [ch.bit,step]; rfl
  have frame : t.getReg .x4 = 0x92080 := by rw [ch.frame,if_pos (by simp [batch]),cur]
  have kt := keep.trans ch.toKept
  have fixed : Fixed l s t := fun z _ _ => TopBatch.read_congr kt.mem z
  have mode := (kt.regs .x7 (by decide)).trans q.mode
  obtain ⟨a,j,k,o⟩ := oriented (fixed.rows q.rows) ch kids step
  rcases q.saved with empty|⟨lt,j',hj,addr⟩
  · have fresh : TopSeek.live r = false := by rw [TopSeek.live,rd,empty]; rfl
    simp only [TopSeek.joinCost,TopSeek.joinPC,fresh,batch,Bool.false_eq_true,if_false,if_true] at f d
    obtain ⟨u,g,atPC,row,cursor,_⟩ := (LowerFrames.site l).batch_draw d o.other.span o.draw.span
    have large : i < 2^64 := by
      rw [← q.step,TopBatch.read]
      exact lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64)
    have done : TopSeek.done t = decide (i ≥ v.total) := by
      rw [TopSeek.done,st,o.count,BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt large,
        small (by have := v.short; omega)]
      by_cases h : i < v.total <;> simp [h, show i ≥ v.total ↔ ¬ i < v.total by omega]
    rw [done] at g atPC
    by_cases hi : i ≥ v.total
    · rw [if_pos (decide_eq_true hi)] at g atPC
      exact ⟨u,_,(e.trans f).trans g,by decide,kt.trans row.toKept,row.frame.trans frame,
        .inl ⟨hi,atPC.trans (by cases l <;> rfl)⟩⟩
    · rw [if_neg (by simpa using hi)] at g atPC
      exact ⟨u,_,(e.trans f).trans g,by decide,kt.trans row.toKept,row.frame.trans frame,
        .inr ⟨atPC,(row.regs _ (by decide)).trans mode,row.step.trans st,row.side.trans side,
          by omega,⟨a,j,k,o.move row⟩,0,Nat.zero_le _,cursor.trans o.other.first⟩⟩
  · have live : TopSeek.live r = true := by
      have := bounds l
      unfold partner at addr
      split at addr <;> rw [TopSeek.live,rd,addr] <;> apply bne_iff_ne.mpr <;>
        intro h <;> rw [← BitVec.toNat_inj,small (by omega),show (0:Word).toNat = 0 from rfl] at h <;> omega
    rw [TopSeek.joinCost,if_pos live] at f
    rw [TopSeek.joinPC,if_pos live] at d
    exact ⟨t,_,e.trans f,by decide,kt,frame,.inr ⟨d,mode,st,side,lt,⟨a,j,k,o⟩,
      j',hj,by rw [ch.cursor,rd,addr]⟩⟩

#print axioms State.draw

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
