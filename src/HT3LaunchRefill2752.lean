import HT3LaunchDrain2752
import HT3LaunchGroupDecision2752

/-! Recover the list cursors for a lazy refill. The first children
of 128 have been written, so their STARTs must come from the run. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x z y o : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

/-- Only LIMIT and the left link still need their original heap
values. END can be the result of a completed insertion. -/
theorem draw_row {j : Nat} {w : List Word} (a : Seeking m s z w j)
    (r : Loaded m h seed ra sp s) (lo : 2 ≤ j) (hi : j < 412)
    (lim : untouched w (addr j + 8)) (child : untouched w (addr j + 16))
    (room : (word z (addr j) 4).toNat <
      (((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64).toNat) : DrawRow z j := by
  obtain ⟨ref,_,_,_,i,b,heap,mem⟩ := a.live.installed r a.link
  have node := frame_bounds (j := j) (by omega) (by omega)
  have get (off : Nat) := live_word mem j off node.1.align
  have data := heap.readback j (by omega) (by omega)
  refine ⟨lo,hi,?_,?_,?_⟩
  · rw [ref]
    have addrEq := Frames.addr_nat (j := j) (by omega)
    intro eq
    rw [eq] at addrEq
    change 0x92040 = _ at addrEq
    omega
  · rw [(get 8 lim).trans (congrArg (BitVec.zeroExtend 64) data.limit),BitVec.ult]
    exact decide_eq_true room
  · have left := data.left
    rw [if_pos hi] at left
    refine (get 16 child).trans ((congrArg (BitVec.zeroExtend 64) left).trans ?_)
    have small := Frames.addr_nat (j := 2*j) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem Decision64.row (d : Decision64 m h s t u v x z) (r : Loaded m h seed ra sp s)
    (a : Seeking m s z writes64 64) : DrawRow z 64 := by
  obtain ⟨_,_,_,_,i,b,heap,mem⟩ := d.live.installed r a.link
  have last := (live_word mem 64 4 (by decide) (by unfold untouched writes64; decide)).trans
    (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).finish)
  apply draw_row a r (by decide) (by decide) (by unfold untouched writes64; decide)
    (by unfold untouched writes64; decide)
  rw [last]
  decide +kernel

/-- Values needed at the next two nonempty lists. -/
structure Refill (y : MachineState) : Prop where
  step : word y (addr 128) 24 = 1
  cursor : word y (addr 128) 28 = 0x48f470
  finish : (word y (addr 128) 4).toNat = 0x3c3050
  left : word y (addr 256) 0 = 0x48f450
  leftEnd : (word y (addr 256) 4).toNat = 0x48f470
  right : word y (addr 257) 0 = 0x48f7f8

theorem Decision64.refill (d : Decision64 m h s t u v x z) (a : FourthSeek m h s o k)
    (b : SecondInsertion m h s o t u) (desc : Kept z y) : Refill y := by
  have prior := b.pending a
  have fifth := d.before.seek
  obtain ⟨_,f,g,_,_,_,ins,_,asc,_,_,_,_,_,_,down,_⟩ := fifth.trace
  have kept (q : Word) (hq : q ∈ [addr 128+24, addr 128, addr 256, addr 257]) :
      y.getMem q = v.getMem q := by
    refine (congrFun desc.mem q).trans ((d.compared.keep q ?_).trans
      (d.before.group.preserved.keep q ?_ ?_ ?_))
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> decide
  have first (q : Word) (hq : q ∈ [addr 256,addr 257]) : y.getMem q = u.getMem q := by
    refine (kept q (.tail _ (.tail _ hq))).trans ((congrFun down.mem q).trans
      ((asc.keep q ?_).trans (ins.join.keep q ?_ ?_ (.inr ?_) (.inl ?_))))
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (extractWord32 (y.getMem (addr 128+24)) 0).zeroExtend 64 = _
    rw [kept _ (by decide)]; exact fifth.step128
  · change (extractWord32 (y.getMem (addr 128+24)) 1).zeroExtend 64 = _
    rw [kept _ (by decide)]; exact fifth.cursor128
  · change ((extractWord32 (y.getMem (addr 128)) 1).zeroExtend 64).toNat = _
    rw [kept _ (by decide),BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
    exact fifth.finish
  · rw [← first_eq,TopSeek.first,first _ (by decide)]
    exact prior.start
  · change ((extractWord32 (y.getMem (addr 256)) 1).zeroExtend 64).toNat = _
    rw [first _ (by decide),BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
    exact prior.finish
  · rw [← first_eq,TopSeek.first,first _ (by decide)]
    exact b.start

#print axioms draw_row
#print axioms Decision64.row
#print axioms Decision64.refill
end Alias29.U2752.HT3.Launch.Group
