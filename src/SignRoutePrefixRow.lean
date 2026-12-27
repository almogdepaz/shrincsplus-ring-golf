import SignRoutePrefixDraw

/-! The draw label and partner interval come from the completed
prefixes. Clip the interval before using the checked partner loop.
A successful comparison stores the next cursor, even at row end. -/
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

theorem bases (l : Layer) (i : Nat) :
    0xc0000 ≤ partner l i ∧ partner l i % 8 = 0 ∧
    partner l i+64*grand l+32 ≤ 2^24 := by
  have := bounds l
  unfold partner
  split <;> omega

theorem Draw.range (d : Draw v i s) :
    TopSeek.Span (TopSeek.current s) 32 ∧ LowerSeek.Entry (TopSeek.current s) ∧
    (TopSeek.long s = false → ∃ j ≤ grand l, TopSeek.clipped s = w (partner l i+32*j)) := by
  obtain ⟨a,j,k,o⟩ := d.info
  have := bounds l
  have b := bases l i
  have ht := v.short
  have lt := d.live
  have ha := o.dest
  have ha' : a % 8 = 0 := by rcases ha with rfl|rfl <;> omega
  have dx : TopSeek.displacement s = w (32*(i/2)) := by
    rw [TopSeek.displacement,d.step,← BitVec.toNat_inj,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
      small (by omega)]
    omega
  have curr : TopSeek.current s = w (a + 32*(i/2)) := by
    rw [TopSeek.current,o.draw.first,dx]
    exact bv_ofNat_add _ _
  rw [curr]
  refine ⟨?_,?_,?_⟩
  · unfold TopSeek.Span MEMORY_BYTES
    rw [small (by omega)]; omega
  · unfold LowerSeek.Entry
    rw [small (by omega)]; omega
  intro ok
  have bt : (bit i).toNat ≤ 1 := by rcases bits i with e|e <;> rw [e] <;> decide
  let y := i/2+(bit i).toNat
  have sy : y ≤ grand l+1 := by unfold y; omega
  have stop : TopSeek.limit s = w (partner l i+32*y) := by
    rw [TopSeek.limit,o.other.first,dx,d.side,← BitVec.toNat_inj,BitVec.toNat_add,
      BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      small (by omega),small (by omega),small (by omega)]
    unfold y
    omega
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,d.mode]; rfl
  have sj := o.lsize
  rw [TopSeek.clipped,mode,ok]
  by_cases within : TopSeek.within s = true
  · have lo := within
    rw [TopSeek.within,stop,o.other.last,BitVec.ult,small (by omega),small (by omega),
      decide_eq_true_eq] at lo
    rw [if_neg (by simp [within])]
    exact ⟨y,by omega,stop⟩
  · rw [if_pos (by simp [Bool.eq_false_iff.mpr within])]
    exact ⟨j,sj,o.other.last⟩

def Advanced (l : Layer) (i : Nat) (s t : MachineState) :=
  t.pc = seekPC l ∧ ∃ u, TopSeek.Kept s u ∧ u.getReg .x4 = 0x92080 ∧
    u.getReg .x13 = w i ∧ TopSeek.Write u t (TopSeek.incWord u)

def Found (l : Layer) (i : Nat) (s t : MachineState) :=
  t.pc = loc (seekPC l) (matchedIndex (seekPC l)) ∧
    LowerSeek.Entry (t.getReg .x17) ∧ LowerSeek.Entry (t.getReg .x18) ∧
    ∃ u j, TopSeek.Kept s u ∧ u.getReg .x4 = 0x92080 ∧ j ≤ grand l ∧
      TopSeek.Write u t (replaceWord32 (u.getMem (TopSeek.stateAddr u)) 1
        ((w (partner l i+32*j)).truncate 32))

theorem Draw.search (d : Draw v i s) (cur : s.getReg .x4 = 0x92080) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4*grand l+20 ∧
      (Advanced l i s t ∨ Found l i s t) := by
  have site := LowerFrames.site l
  obtain ⟨a,j,n,o⟩ := d.info
  obtain ⟨r,e,pc,f⟩ := site.shared.range d.pc o.other.span o.draw.span
  have rs := f.step.trans d.step
  have rc := f.frame.trans cur
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,d.mode]; rfl
  by_cases big : TopSeek.long s = true
  · rw [TopSeek.rowPC,mode,big] at pc
    rw [TopSeek.rowCost,if_pos mode,if_pos big] at e
    obtain ⟨t,g,dest,wr,_⟩ := site.shared.advance pc (by rw [rc]; unfold TopSeek.Span; decide)
    exact ⟨t,_,e.trans g,by omega,.inl ⟨dest,r,f.toKept,rc,rs,wr⟩⟩
  rw [TopSeek.rowPC,mode,Bool.eq_false_iff.mpr big] at pc
  obtain ⟨span,entry,clip⟩ := d.range
  obtain ⟨u,g,here,keep,x4,x13,_,x16,x20,_,x22⟩ := site.shared.scan pc
    (by rw [f.drawPtr]; exact span)
  have ucur := x4.trans rc
  have ustep := x13.trans rs
  have both := f.toKept.trans keep
  have bound : TopSeek.rowCost s ≤ 14 := by unfold TopSeek.rowCost; split_ifs <;> decide
  obtain ⟨y,ly,lim⟩ := clip (Bool.eq_false_iff.mpr big)
  obtain ⟨x,lx,pos⟩ := d.pos
  rw [f.cursor,pos] at x16
  rw [f.stop,lim] at x22
  have b := bases l i
  by_cases more : x ≤ y
  · obtain ⟨t,k,loop,le,_,result⟩ := site.partners here
      (by rw [ucur]; decide) (by rw [ucur]; decide) (by rw [ucur]; decide)
      (by rw [x20,f.drawPtr]; exact entry) (by rw [x16,small (by omega)]; omega)
      (y-x) (by unfold TopSeek.Span MEMORY_BYTES; rw [x16,small (by omega)]; omega)
      (by rw [x22,x16,small (by omega),small (by omega)]; omega)
    refine ⟨t,_,(e.trans g).trans loop,by omega,?_⟩
    rcases result with ⟨_,dest,wr⟩|⟨z,hz,_,_,dest,wr,_,_,left,right⟩
    · exact .inl ⟨dest,u,both,ucur,ustep,wr⟩
    · have next : TopSeek.slot u z+32 = w (partner l i+32*(x+z+1)) := by
        rw [TopSeek.slot,x16]
        change w (partner l i+32*x)+w (32*z)+w 32 = _
        rw [show w (partner l i+32*x)+w (32*z) = w (partner l i+32*x+32*z)
          from bv_ofNat_add _ _,show w (partner l i+32*x+32*z)+w 32 =
          w (partner l i+32*x+32*z+32) from bv_ofNat_add _ _]
        congr 1
        omega
      rw [next] at wr
      exact .inr ⟨dest,left,right,u,x+z+1,both,ucur,by omega,wr⟩
  · have past : TopSeek.past u = true := by
      rw [TopSeek.past,x16,x22,BitVec.ult,small (by omega),small (by omega),
        decide_eq_false (by omega)]
      rfl
    obtain ⟨z,cmp,next,k⟩ := site.shared.exhaust here past
    have zcur := k.frame.trans ucur
    obtain ⟨t,last,dest,wr,_⟩ := site.shared.advance next
      (by rw [zcur]; unfold TopSeek.Span; decide)
    exact ⟨t,_,((e.trans g).trans cmp).trans last,by omega,
      .inl ⟨dest,z,both.trans k.toKept,zcur,k.step.trans ustep,wr⟩⟩

#print axioms Draw.search

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
