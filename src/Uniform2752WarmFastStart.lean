import Uniform2754ChainWarmProofTraceLagHornerMenuStack

/-!
# The warm starts without the `n > 10` fallback

`stackPrices` (Uniform2754ChainWarmProofTraceLagHornerMenuStack) evaluates its value at `n > 10`
by `stack`, the 521-fuel `programWord`, because `basketEq` asks for fuel `Draws.ceiling J C + n`,
and the ceilings are 510. The kernel cannot evaluate that fallback at `n ≥ 11` within 24 GiB.

The recursion only spends fuel once per ladder level and once per draw, so the fuel it needs is
the ladder length plus `n`. The ladders have 8 levels. `RealizeR` states `Realize` with the ladder
rank in place of the height, and `basketEqR` asks for `length + n < 521`. That gives
`stackPrices = stackPricesF`, where `stackPricesF` is the same definition with cutoff 28, and
hence `earlyStart`, `lateStart`, `soloValue` and `rearValue` equal their fast forms. No definition
of the warm proof changes and no value moves; the fast forms are only what the kernel evaluates.

No hypotheses: every statement is closed. The side conditions (ladder lengths, ceilings) are
discharged by `decide +kernel`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct
namespace General

namespace Fast

variable {L R : ℕ} {V : ℕ → ℕ → Ticket} {T : Recipe} {w : Stream}

/-- `Realize` with fuel counted by the ladder rank `r`, not by the height. -/
def RealizeR (L R : ℕ) (V : ℕ → ℕ → Ticket) (T : Recipe) (w : Stream)
    (h r : ℕ) (out : WarmMini.Row) := ∀ d k n, r+n < d → table L R V T w d h k n = out n k

theorem splitBridgeR {h k d n r : ℕ} {a : ℕ → ℕ} (hd : r+1+n ≤ d)
    (ht : ∀ b,fee L R (V h b) = a b)
    {lower : WarmMini.Row} (before : RealizeR L R V T w (T.down h) r lower) :
    (∑ m ∈ range ((k+h-1)/h+1),roundUp m 1 m.factorial *
          jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) =
      WarmMini.General.split h k n a lower (min n ((k+h-1)/h)) := by
  rw [splitEq]
  rw [← Finset.sum_subset (s₁:=range (min n ((k+h-1)/h)+1))
      (s₂:=range ((k+h-1)/h+1)) (range_mono (by omega)) (f:=fun m =>
        roundUp m 1 m.factorial * jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) ?_]
  · apply sum_congr rfl
    intro m hm
    have mn : m ≤ n := by rw [mem_range] at hm;omega
    rw [jumpClosed _ _ ht,if_pos mn,←mul_assoc]
    by_cases e : k ≤ m*h
    · simp only [if_pos e,Nat.sub_eq_zero_of_le e]
      have eq := before d 0 (n-m) (by omega)
      cases d with
      | zero => omega
      | succ d =>
        rw [table,step,if_pos rfl] at eq
        rw [eq]
    rw [if_neg e,before _ _ _ (by omega)]
  intro m hm hn
  rw [mem_range] at hm hn
  rw [jumpClosed _ _ ht,if_neg (by omega),mul_zero]

theorem realizeRowR {z h r : ℕ} {a start : ℕ → ℕ} {M : WarmMini.General.Draw} {lower : WarmMini.Row}
    (hh : 0 < h)
    (hw : ∀ m,w m R = start m)
    (ht : ∀ b,fee L R (V h b) = a b)
    (hq : ∀ k,T.quote h k = mode z h k)
    (hm : ∀ b k (g : ℕ → ℕ),M b g k =
      ∑ i ∈ T.bands h,WarmMini.draw i k (fee L R (V i b)) g)
    (before : RealizeR L R V T w (T.down h) r lower) :
    RealizeR L R V T w h (r+1) (WarmMini.General.row z h a start M lower) := by
  intro d k n hd
  induction d generalizing n k with
  | zero => omega
  | succ d ih =>
    rw [table,canonicalEq,rowEq]
    unfold step WarmMini.General.body
    by_cases hk : k=0
    · simp only [if_pos hk,hw]
    simp only [if_neg hk,hq,mode]
    by_cases h1 : (z >>> (2*(k-1))) % 4=1
    · simp only [if_pos h1]
      cases n with
      | zero => simp [jump]
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,hm n]
        apply sum_congr rfl
        intro i _
        rw [jump,jump,ih _ _ (by omega)]
        simp only [WarmMini.draw,viaMini,roundUp,pow_one]
        rfl
    simp only [if_neg h1]
    by_cases h2 : (z >>> (2*(k-1))) % 4=2
    · simp only [if_pos h2]
      have le : k ≤ (k+h-1)/h*h := by
        have e := Nat.mod_add_div (k+h-1) h
        have r := Nat.mod_lt (k+h-1) hh
        rw [Nat.mul_comm]
        omega
      rw [if_pos le]
      exact splitBridgeR (by omega) ht before
    simp only [if_neg h2,hw]

theorem compiledR (C : Cost) (start : ℕ → ℕ)
    (hc : ∀ i b,fee L R (V i b) = C i b) (hw : ∀ n,w n R = start n)
    (hs : ∀ k,T.quote 0 k = Move.draw) (hb : T.bands 0 = ∅)
    (h : ℕ) (l : List (ℕ × ℕ × Finset ℕ)) (hl : shape T h l) :
    RealizeR L R V T w h l.length (schedule C start l) := by
  induction l generalizing h with
  | nil =>
    change h=0 at hl
    subst h
    intro d k n hd
    cases d with
    | zero => omega
    | succ d => simp only [table,step,hs,hb,sum_empty,schedule,base,hw]
  | cons f l ih =>
    rcases f with ⟨z,k,H⟩
    rw [shape] at hl
    obtain ⟨rfl,hh,hd,rfl,hq,hl⟩ := hl
    rw [schedule]
    exact realizeRowR hh hw (hc _) hq (fun b k g => by simp only [emit,hc]) (ih _ hl)

/-- The ladder's length does not depend on the load or the slot. -/
theorem ladderLength (q slot J : ℕ) (C : Finset Wide.Ticket) (n h : ℕ) :
    (ladder q slot J C n h).length = (ladder 0 0 J C n h).length := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [ladder,ladder]
    split
    · rfl
    simp only [List.length_cons,ih]

/-- `basketEq` with fuel counted by the ladder length. -/
theorem basketEqR (L B q slot J : ℕ) (C : Finset Wide.Ticket) (M : Finset Wide.Ticket → Op)
    (V : ℕ → ℕ → Ticket) (w : Stream) (F : Cost) (start : ℕ → ℕ)
    (hf : ∀ i b,fee L B (V i b)=F i b) (hw : ∀ n,w n B = start n)
    (k n : ℕ) (hn : (ladder 0 0 J C (Draws.ceiling J C) (Draws.ceiling J C)).length+n<521) :
    programWord (basket J C (PhysicalSum.ChainRim.rule q slot) M)
      (fun i => transfer L (V i)) w 521 (Draws.ceiling J C) k n B =
      basketValue q slot J C F start n k := by
  rw [←tableEq]
  rw [←ladderLength q slot] at hn
  refine compiledR F start hf hw (fun _ => rfl) ?_ _ _ (ladderValid _ _ _ _ _ _ _ le_rfl) 521 k n hn
  change Draws.live J C 0 = ∅
  ext i
  simp [Draws.live];omega

#print axioms basketEqR

/-- The rank condition, for the menus that `stackPrices` is used with. -/
def Short (J : Fin 4 → ℕ) := ∀ i : Fin 4,
  (ladder 0 0 (J i) (catalogue i (J i)) (Draws.ceiling (J i) (catalogue i (J i)))
    (Draws.ceiling (J i) (catalogue i (J i)))).length + 28 < 521

def stackPricesF (q L B : ℕ) (J due slot : Fin 4 → ℕ) (M : Finset Wide.Ticket → Op) (V : TicketRates) :
    List (Fin 4) → ℕ → ℕ
  | [],n => if n=0 then 1 else 0
  | i::l,n =>
    if n > 28 then stack q L J due slot M V (i::l) n B else
    let C := catalogue i (J i)
    let inside := stackPricesF q L B J due slot M V l
    let F := fun h b => fee L B (V (supportedAt (J i) C h) b)
    basketValue q (slot i) (J i) C F inside n (due i)

theorem stackEqR (q L B : ℕ) (J due slot : Fin 4 → ℕ)
    (M : Finset Wide.Ticket → Op) (V : TicketRates) (l : List (Fin 4))
    (n : ℕ) (hc : Short J) :
    stack q L J due slot M V l n B = stackPricesF q L B J due slot M V l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [stackPricesF]
    split
    · rfl
    let C := catalogue i (J i)
    let w := stack q L J due slot M V l
    let A := stackPricesF q L B J due slot M V l
    have eq (k : ℕ) : w k B = A k := ih k
    rw [stack,wordLayer]
    exact basketEqR L B q (slot i) (J i) C M (fun h => V (supportedAt (J i) C h))
      w _ A (fun _ _ => rfl) eq (due i) n (by have := hc i;unfold C;omega)

theorem stackPricesEq (q L B : ℕ) (J due slot : Fin 4 → ℕ)
    (M : Finset Wide.Ticket → Op) (V : TicketRates) (l : List (Fin 4)) (n : ℕ)
    (hc : ∀ i, Draws.ceiling (J i) (catalogue i (J i)) + 10 < 521) (hr : Short J) :
    stackPrices q L B J due slot M V l n = stackPricesF q L B J due slot M V l n := by
  rw [←stackEq q L B J due slot M V l n hc,stackEqR q L B J due slot M V l n hr]

#print axioms stackPricesEq

theorem shortEarly : Short (fun _ => 8) := by unfold Short; decide +kernel
theorem shortLate : Short ceilingDepth := by unfold Short; decide +kernel
theorem ceilEarly : ∀ i : Fin 4, Draws.ceiling ((fun _ => 8) i) (catalogue i ((fun _ => 8) i)) + 10 < 521 := by
  decide +kernel
theorem ceilLate : ∀ u : Fin 4, Draws.ceiling (ceilingDepth u) (catalogue u (ceilingDepth u)) + 10 < 521 := by
  decide +kernel

def earlyStartF (L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  stackPricesF q L B (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (fun i => 4+i.val) (earlyOp q big) (earlyOffer q big) (earlySlots m d [0,1,2,3])

def lateStartF (L B q l : ℕ) (m : Mask) (big : Bool) :=
  stackPricesF q L B ceilingDepth
    (fun i => floorDue q (Ordinary2754.cap q) i l)
    (fun i => 8+i.val) (later q big) (lateOffer q big) (menuSlots (fun i => i ∈ m))

def soloValueF (L B q l : ℕ) (i : Fin 4) (big : Bool) (n : ℕ) :=
  let C := catalogue i (ceilingDepth i)
  if n > 28 then
    programWord (basket (ceilingDepth i) C ((program q 0).late i) (later q big))
      (fun h => latePass L q big (supportedAt (ceilingDepth i) C h))
      one 521 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i l) n B
  else
  let F := fun h b => fee L B (lateOffer q big (supportedAt (ceilingDepth i) C h) b)
  basketValue q (8+i.val) (ceilingDepth i) C F (fun k => if k=0 then 1 else 0)
    n (floorDue q (Ordinary2754.cap q) i l)

def rearValueF (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  match Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i) then soloValueF L B q l i big n
    else lateStartF L B q q m big n
  | none => lateStartF L B q q m big n

theorem earlyStartEq (L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :
    earlyStart L B q d m big = earlyStartF L B q d m big := by
  funext n
  exact stackPricesEq _ _ _ _ _ _ _ _ _ n ceilEarly shortEarly

theorem lateStartEq (L B q l : ℕ) (m : Mask) (big : Bool) :
    lateStart L B q l m big = lateStartF L B q l m big := by
  funext n
  exact stackPricesEq _ _ _ _ _ _ _ _ _ n ceilLate shortLate

theorem soloValueEq (L B q l : ℕ) (i : Fin 4) (big : Bool) (n : ℕ) :
    soloValue L B q l i big n = soloValueF L B q l i big n := by
  unfold soloValue soloValueF
  dsimp only
  by_cases h28 : n > 28
  · rw [if_pos h28,if_pos (by omega)]
  rw [if_neg h28]
  by_cases h10 : n > 10
  · rw [if_pos h10]
    simp only [lateTransfer]
    exact basketEqR L B q (8+i.val) (ceilingDepth i) (catalogue i (ceilingDepth i)) (later q big)
      (fun z => lateOffer q big (supportedAt (ceilingDepth i) (catalogue i (ceilingDepth i)) z)) one _ _
      (fun _ _ => rfl) (fun _ => rfl) (floorDue q (Ordinary2754.cap q) i l) n
      (by have := shortLate i;omega)
  rw [if_neg h10]

theorem rearValueEq (L B q l : ℕ) (m : Mask) (big : Bool) :
    rearValue L B q l m big = rearValueF L B q l m big := by
  funext n
  unfold rearValue rearValueF
  rw [lateStartEq]
  cases Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | none => rfl
  | some i =>
    dsimp only
    split
    · exact soloValueEq ..
    · rfl

#print axioms earlyStartEq
#print axioms lateStartEq
#print axioms soloValueEq
#print axioms rearValueEq
