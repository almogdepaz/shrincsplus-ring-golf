import WarmGather2752
import WarmFlip2752

namespace WarmRepack2752
open WarmRaw2752 WarmChain2752 WarmPacked2752 WarmForward2752 WarmSheet2752
open WarmAction2752 (Plan)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def front (D E w : Nat) :=
  let b := 51*E+4
  encode (plane (WarmFront2752.box D)) (fun n =>
    encode (51*D+4) (fun i =>
      if i ≤ n then WarmQuadrant2752.read w b ((E-n)*(E+1)+i) else 0) (D+1)) (D+1)

def rear (D E : Nat) (q : WarmGather2752.Quad) :=
  eval (WarmRear2752.box D) (WarmGather2752.row E q) D

variable {D E : Nat} {s : Slot} {x y : Mode} {plan : Plan}

theorem front_eq (le : D ≤ E) (h : WarmFlip2752.Checked E s x plan)
    (same : WarmShare2752.same x y (fees s) = true) :
    front D E (WarmPass2752.value (WarmFront2752.box E) x E (fees s) plan s.root) =
      single (WarmFront2752.box D) D s y := by
  obtain ⟨a,b,c,d,e,ok⟩ := h
  apply WarmFlip2752.encode_congr
  intro n hn
  have eq := WarmShare2752.share same s.root n
  unfold coeff WarmRect2752.rect
  have one (p : Nat) (a : Nat → Nat) : encode p a 1 = a 0 := by simp [encode]
  simp only [WarmFront2752.box,one]
  apply WarmFlip2752.encode_congr
  intro i _
  by_cases hi : i ≤ n
  · simp only [if_pos hi,WarmAxis2752.turn,WarmAxis2752.orient,Nat.zero_le,if_true,
      WarmQuadrant2752.axis,Bool.false_eq_true,if_false,WarmChoice2752.atR,← eq]
    exact WarmPass2752.early a b c d e ok (by omega : n ≤ E) i hi
  · simp [WarmAxis2752.turn,WarmAxis2752.orient,hi]

theorem rear_eq (le : D ≤ E) (h : WarmGather2752.Checked E s x plan)
    (same : WarmShare2752.same x y (fees s) = true) :
    rear D E (WarmGather2752.collect E s x plan) = single (WarmRear2752.box D) D s y := by
  apply WarmGather2752.eval_eq
  intro n hn t i ht hi
  unfold WarmChoice2752.atR
  rw [← WarmShare2752.share same, WarmGather2752.row_eq h n t i (by omega) ht hi]

end WarmRepack2752
