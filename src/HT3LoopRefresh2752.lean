import HT3LoopMemory2752

/-! A new pair can change a TWIN field referred to by an earlier
output pointer. Keep the order and re-read every flag after marking. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopBatch.Next (Entries Ready Cursor)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

variable {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j z : Nat} {xs : Items} {a : BitVec 256}

def flag (s : MachineState) (x : Nat) := (x,read s (x+28))
def refresh (s : MachineState) (xs : Items) (x : Nat) :=
  xs.map (fun item => flag s item.1) ++ [flag s x]

@[simp] theorem refresh_length (s : MachineState) (xs : Items) (x : Nat) :
    (refresh s xs x).length = xs.length+1 := by simp [refresh]

theorem refresh_pointers (s : MachineState) (xs : Items) (x : Nat) :
    (refresh s xs x).map Prod.fst = xs.map Prod.fst ++ [x] := by
  simp [refresh,flag,Function.comp_def]

theorem entries (input : Entries g s p xs) (x : Nat) (ok : Valid (x+28))
    (lo : g.a ≤ x) (hi : x+32 ≤ g.d)
    (start : g.d ≤ p) (al : p%4 = 0) (room : p+4*xs.length+4 ≤ 2^24)
    (store : read t (p+4*xs.length) = x)
    (keep : ∀ z, Valid z → g.d ≤ z → z < p+4*xs.length → read t z = read s z) :
    Entries g t p (refresh t xs x) := by
  induction xs generalizing p with
  | nil => exact ⟨store,lo,ok,hi,rfl,trivial⟩
  | cons item xs ih =>
    obtain ⟨y,f⟩ := item
    obtain ⟨load,a,valid,le,_,rest⟩ := input
    rw [List.length_cons] at room store keep
    have pos : p+4*xs.length.succ = p+4+4*xs.length := by omega
    rw [pos] at store
    exact ⟨(keep p ⟨al,by omega⟩ start (by omega)).trans load,a,valid,le,rfl,
      ih rest (by omega) (by omega) (by omega) store (fun z v l h => keep z v l (by omega))⟩

private theorem trunc (x : Nat) (bound : x ≤ 2^24) : ((w x).truncate 32).toNat = x := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,small bound,Nat.mod_eq_of_lt (by omega)]

theorem updated_shared (h : Bounds g p m) (v : Live g p m n s xs i j)
    (destPC : Nat → Word) (pc : t.pc = destPC (if TopCombine.moreSpace s then 324 else 351))
    (reg : RegsPreserved Matched.changed s t)
    (stored : t.getWord32 (TopCombine.used s) = (TopHash.slot s).truncate 32)
    (usedEq : t.getWord32 (s.getReg .x4+52) = (TopCombine.used s+4).truncate 32)
    (frame : Keep g s t)
    (keep : ∀ z, Valid z → g.d ≤ z → z < g.pos xs → read t z = read s z)
    (stop : read t (g.f+4) = g.a+32*(n+1)) :
    let ys := refresh t xs (g.a+32*n)
    Keep g s t ∧ Ready g t ys ∧ Fields g p m (n+1) t ∧ n+1 ≤ g.r+ys.length ∧
    ((t.pc = destPC 324 ∧ Cursor g t ys i j) ∨
     (t.pc = destPC 351 ∧ ys.length = g.cap)) := by
  obtain ⟨_,pos,sep⟩ := v.table h
  have room := v.cur.room
  have slots := v.limit
  have aligned := h.aligned.2
  have upper := g.array.2
  have valid := v.cur.valid.2
  have ctl := v.cur.ready.ctl
  let ys := refresh t xs (g.a+32*n)
  have ptr := stored
  rw [v.cur.ready.position,pos] at ptr
  have store : read t (g.pos xs) = g.a+32*n := by
    rw [TopBatch.read,ptr,trunc _ (by omega)]
  have used : read t (g.f+52) = g.pos ys := by
    have head := usedEq
    rw [ctl.frame,v.cur.ready.position,
      show w g.f + 52 = w (g.f+52) from bv_ofNat_add _ _,
      show w (g.pos xs)+4 = w (g.pos xs+4) from bv_ofNat_add _ _] at head
    rw [TopBatch.read,head,trunc _ valid,TopBatch.Next.Layout.pos,TopBatch.Next.Layout.pos]
    dsimp only [ys]
    rw [refresh_length]
    omega
  have count : ys.length = xs.length+1 := refresh_length _ _ _
  have control : TopBatch.Next.Control g t :=
    ⟨(reg _ (by decide)).trans ctl.frame,
      by rw [reg .x4 (by decide),reg .x6 (by decide)]; exact ctl.ne,
      (reg _ (by decide)).trans ctl.mode,(reg _ (by decide)).trans ctl.kids,
      (reg _ (by decide)).trans ctl.limit⟩
  have ready : Ready g t ys := ⟨control,copyData v.cur.ready.data h frame,used,
    entries v.cur.ready.output _ ⟨by omega,by omega⟩ (by omega) sep le_rfl g.array.1 valid store keep,
    by omega⟩
  have regs : RegsPreserved scratch s t := fun q ne => reg q
    (fun e => ne ((by decide : ∀ r ∈ Matched.changed,r ∈ scratch) _ e))
  refine ⟨frame,ready,v.fields.move h regs frame stop,by change n+1 ≤ g.r+ys.length; omega,?_⟩
  have dest := pc
  split at dest
  · rename_i more
    have avail := v.cur.remaining.mp more
    exact .inl ⟨dest,ready,by rw [refresh_length]; exact avail,v.cur.row,v.cur.col,
      (reg _ (by decide)).trans v.cur.left,(reg _ (by decide)).trans v.cur.right⟩
  · rename_i done
    have size := mt v.cur.remaining.mpr done
    exact .inr ⟨dest,by rw [refresh_length]; omega⟩

theorem updated (h : Bounds g p m) (v : Live g p m n s xs i j)
    (out : Matched.Appended b s t a n m) :
    let ys := refresh t xs (g.a+32*n)
    Keep g s t ∧ Ready g t ys ∧ Fields g p m (n+1) t ∧ n+1 ≤ g.r+ys.length ∧
    ((t.pc = TopCombine.loc b 324 ∧ Cursor g t ys i j) ∨
     (t.pc = TopCombine.loc b 351 ∧ ys.length = g.cap)) := by
  obtain ⟨frame,keep,stop⟩ := unchanged h v out
  exact updated_shared h v (TopCombine.loc b) out.pc out.regs out.stored out.used frame keep stop

#print axioms refresh_pointers
#print axioms entries
#print axioms updated
end Alias29.U2752.HT3.Loop
