import WarmHorner2752

namespace WarmFeed2752
open WarmDemand2752 WarmPath2752 WarmRaw2752 WarmPacked2752 WarmChoice2752
open WarmHorner2752 WarmRep2752
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def branch (x : Mode) (e : Rows) (h : Level) (ts : List Level) (u : Family)
    (n r : Nat) (prev : Nat → Row) : Row :=
  if r = 0 then e n
  else if single h r then choices x prev (n-1) r (h::ts)
  else if many h r then series x h u r n 0
  else e n

def layer (x : Mode) (e : Rows) (h : Level) (ts : List Level) (u : Family) : Family
  | 0, r => branch x e h ts u 0 r (fun _ => zero)
  | n+1, r => branch x e h ts u (n+1) r (layer x e h ts u n)

def feed (x : Mode) (e : Rows) : List Level → Family
  | [] => fun n r => if r = 0 then e n else zero
  | h::ts => layer x e h ts (feed x e ts)

def out (x : Mode) (e : Rows) (fs : List Level) (r : Nat) : Rows := atR (feed x e fs) r

theorem layer_unit (x : Mode) (h : Level) (ts : List Level) (u : Family) :
    layer x unit h ts u = level x h ts u := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext r
    rw [layer,level,ih]
    rfl

theorem feed_unit (x : Mode) (fs : List Level) : feed x unit fs = raw x fs := by
  induction fs with
  | nil => rfl
  | cons h ts ih => rw [feed, raw, ih, layer_unit]

def zeros : Rows := fun _ => zero
def plus (a b : Rows) : Rows := fun n => add (a n) (b n)
def times (k : Nat) (a : Rows) : Rows := fun n => scale k (a n)

theorem combine_nil (x : Mode) (u : Family) (r : Nat) : combined x u r [] = zeros := by
  funext n
  cases n <;> rfl

theorem combine_cons (x : Mode) (u : Family) (r : Nat) (f : Level) (fs : List Level) :
    combined x u r (f::fs) =
    plus (times (WarmAction2752.price r f.v) (Inc x f (atR u (r-f.v)))) (combined x u r fs) := by
  funext n
  cases n with
  | zero =>
    funext s i
    simp [combined,plus,times,Inc,add,scale,zero]
  | succ n => rfl

theorem stage_step (x : Mode) (u : Family) (r j : Nat) (h : Level) :
    stage x h u r j =
      if j ≤ (r+h.v-1)/h.v then
        plus (Inc x h (stage x h u r (j+1))) (times (WarmAction2752.weight j) (atR u (r-j*h.v)))
      else zeros := by
  split
  next hj => exact funext (fun n => (stage_eq hj n).symm)
  next hj =>
    funext n
    cases n <;> simp [stage,series,hj,zeros]

theorem layer_eq (x : Mode) (e : Rows) (h : Level) (ts : List Level) (u : Family) (r : Nat) :
    atR (layer x e h ts u) r =
      if r = 0 then e
      else if single h r then combined x (layer x e h ts u) r (h::ts)
      else if many h r then stage x h u r 0
      else e := by
  funext n
  cases n with
  | zero =>
    simp only [atR,layer,branch,choices_zero x (fun _ => zero) _ _ _ (fun _ _ => rfl)]
    (repeat' split) <;> rfl
  | succ n =>
    simp only [atR,layer,branch,Nat.add_sub_cancel]
    (repeat' split) <;> rfl

end WarmFeed2752
