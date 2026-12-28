import WarmPass2752
import WarmRear2752

namespace WarmGather2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmQuadrant2752
open WarmForward2752 WarmChain2752 WarmPass2752 WarmRear2752
open WarmAction2752 (Plan)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Quad where
  ll : Nat
  lh : Nat
  hl : Nat
  hh : Nat

def get (q : Quad) (a b : Bool) :=
  if a then (if b then q.hh else q.hl) else (if b then q.lh else q.ll)

def source (D : Nat) (s : Slot) (x : Mode) (plan : Plan) (a b : Bool) :=
  value (rear D a b) x D (fees s) plan s.root

def collect (D : Nat) (s : Slot) (x : Mode) (plan : Plan) : Quad :=
  let f := source D s x plan
  ⟨f false false,f false true,f true false,f true true⟩

theorem get_collect (D : Nat) (s : Slot) (x : Mode) (plan : Plan) (a b : Bool) :
    get (collect D s x plan) a b = source D s x plan a b := by
  cases a <;> cases b <;> rfl

def row (D : Nat) (q : Quad) : Rows := fun n s i =>
  let a := upper D s
  let b := upper D i
  let g := rear D a b
  WarmQuadrant2752.read (get q a b) g.bits (location g D n s i)

def gather (D : Nat) (q : Quad) := eval (box D) (row D q) D

def Checked (D : Nat) (s : Slot) (x : Mode) (plan : Plan) : Prop :=
  (s.j,s.far) ∈ WarmMenuFields2752.slots ∧ 8 ≤ s.j ∧ 12 ≤ x.pad ∧ x.pad ≤ 194 ∧
    s.root ≤ 512 ∧ ∀ a b, covered (rear D a b) x D (fees s) plan s.root = true

variable {s : Slot} {x : Mode} {D : Nat} {plan : Plan}

theorem row_eq (ok : Checked D s x plan) (n t i : Nat) (hn : n ≤ D)
    (ht : t ≤ n) (hi : i ≤ n) :
    row D (collect D s x plan) n t i = raw x (fees s) n s.root t i := by
  obtain ⟨a,b,c,d,e,f⟩ := ok
  simp only [row,get_collect,source]
  exact late a b c d e hn t i ht hi (f _ _)

theorem eval_eq (D : Nat) (u v : Rows) (eq : ∀ n ≤ D, ∀ s i, s ≤ n → i ≤ n → u n s i = v n s i) :
    eval (box D) u D = eval (box D) v D := by
  have h : ∀ n ≤ D, coeff (box D) u n = coeff (box D) v n := by
    intro n hn
    apply congrArg (WarmRect2752.rect (box D))
    funext s i
    by_cases hs : s ≤ n
    · by_cases hi : i ≤ n
      · simp [WarmAxis2752.turn,WarmAxis2752.orient,axis,box,hs,hi,eq n hn s i hs hi]
      · simp [WarmAxis2752.turn,WarmAxis2752.orient,hi]
    · simp [WarmAxis2752.turn,WarmAxis2752.orient,hs]
  unfold eval
  suffices ∀ k ≤ D+1, encode (plane (box D)) (coeff (box D) u) k =
      encode (plane (box D)) (coeff (box D) v) k from this _ (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    rw [encode,encode,h k (by omega),ih (by omega)]

theorem gather_eq (ok : Checked D s x plan) :
    gather D (collect D s x plan) = single (box D) D s x :=
  eval_eq D _ _ (fun n hn t i ht hi => row_eq ok n t i hn ht hi)

theorem shared {y : Mode} (ok : Checked D s x plan)
    (same : WarmShare2752.same x y (fees s) = true) :
    gather D (collect D s x plan) = single (box D) D s y := by
  rw [gather_eq ok]
  apply eval_eq
  intro n hn t i ht hi
  unfold WarmChoice2752.atR
  rw [WarmShare2752.share same]

end WarmGather2752
