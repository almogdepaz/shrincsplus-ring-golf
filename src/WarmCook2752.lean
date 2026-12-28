import WarmFeed2752

namespace WarmCook2752
open WarmDemand2752 WarmPath2752 WarmRaw2752 WarmPacked2752 WarmChoice2752
open WarmHorner2752 WarmFeed2752
open WarmRep2752 (Inc)
set_option maxHeartbeats 2400000
set_option Elab.async false

def applyN (x : Mode) (h : Level) : Nat → Rows → Rows
  | 0, a => a
  | j+1, a => applyN x h j (Inc x h a)

def terms (x : Mode) (h : Level) (r : Nat) (u : Nat → Rows) : Nat → Nat → Rows
  | _, 0 => zeros
  | j, n+1 => plus (terms x h r u (j+1) n)
      (times (WarmAction2752.weight j) (applyN x h j (u (r-j*h.v))))

theorem inc_add (x : Mode) (h : Level) (a b : Rows) :
    Inc x h (plus a b) = plus (Inc x h a) (Inc x h b) := by
  funext n s i
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hs : s = 0 <;> by_cases hi : i = 0 <;>
      simp [Inc, plus, push, add, hs, hi, Nat.mul_add] <;> ac_rfl

theorem inc_scale (x : Mode) (h : Level) (m : Nat) (a : Rows) :
    Inc x h (times m a) = times m (Inc x h a) := by
  funext n s i
  cases n with
  | zero => simp [Inc,times,scale,zero]
  | succ n =>
    by_cases hs : s = 0 <;> by_cases hi : i = 0 <;>
      simp [Inc, times, push, scale, hs, hi, Nat.mul_add, Nat.mul_left_comm]

theorem power_zero (x : Mode) (h : Level) (j : Nat) : applyN x h j zeros = zeros := by
  have e : Inc x h zeros = zeros := by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact push_zero x h n
  induction j with
  | zero => rfl
  | succ j ih => rw [applyN,e,ih]

theorem power_add (x : Mode) (h : Level) (j : Nat) (a b : Rows) :
    applyN x h j (plus a b) = plus (applyN x h j a) (applyN x h j b) := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih => simp only [applyN,inc_add,ih]

theorem power_scale (x : Mode) (h : Level) (j m : Nat) (a : Rows) :
    applyN x h j (times m a) = times m (applyN x h j a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => simp only [applyN,inc_scale,ih]

theorem expand (x : Mode) (h : Level) (r : Nat) (u : Family) (j n : Nat)
    (bound : j+n = (r+h.v-1)/h.v+1) :
    applyN x h j (stage x h u r j) = terms x h r (atR u) j n := by
  induction n generalizing j with
  | zero => rw [stage_step, if_neg (by omega), power_zero, terms]
  | succ n ih =>
    rw [stage_step, if_pos (by omega), power_add, power_scale, terms, ← ih (j+1) (by omega)]
    rfl

def draw (x : Mode) (r : Nat) (u : Nat → Rows) : List Level → Rows
  | [] => zeros
  | f::fs => plus (times (WarmAction2752.price r f.v) (Inc x f (u (r-f.v)))) (draw x r u fs)

def cook (x : Mode) (e : Rows) : Nat → List Level → Nat → Rows
  | 0, _, _ => e
  | _+1, [], r => if r = 0 then e else zeros
  | n+1, h::ts, r =>
    if r = 0 then e
    else if single h r then draw x r (cook x e n (h::ts)) (h::ts)
    else if many h r then terms x h r (cook x e n ts) 0 ((r+h.v-1)/h.v+1)
    else e

theorem draw_eq (x : Mode) (r : Nat) (u : Nat → Rows) (v : Family) (fs : List Level)
    (agree : ∀ f ∈ fs, u (r-f.v) = atR v (r-f.v)) :
    draw x r u fs = combined x v r fs := by
  induction fs with
  | nil => rw [draw,combine_nil]
  | cons f fs ih =>
    rw [draw,combine_cons,agree f (by simp),ih (fun g hg => agree g (by simp [hg]))]

theorem terms_eq (x : Mode) (h : Level) (r : Nat) (u v : Nat → Rows) (j n : Nat)
    (agree : ∀ l ≤ r, u l = v l) :
    terms x h r u j n = terms x h r v j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [terms,terms,ih,agree _ (Nat.sub_le _ _)]

theorem cook_eq (x : Mode) (e : Rows) (n : Nat) (fs : List Level) (r : Nat)
    (pos : ∀ f ∈ fs, 0 < f.v) (fuel : r + fs.length < n) :
    cook x e n fs r = out x e fs r := by
  induction n generalizing fs r with
  | zero => omega
  | succ n ih =>
    cases fs with
    | nil =>
      funext k
      by_cases h : r = 0 <;> simp [cook,out,atR,feed,h,zeros]
    | cons h ts =>
      rw [cook, out, feed, layer_eq]
      simp only [List.length_cons] at fuel
      by_cases z : r = 0
      · rw [if_pos z,if_pos z]
      rw [if_neg z,if_neg z]
      by_cases a : single h r
      · rw [if_pos a,if_pos a]
        apply draw_eq
        intro f hf
        have p := pos f hf
        have eq := ih (h::ts) (r-f.v) pos (by simp only [List.length_cons]; omega)
        rw [out,feed] at eq
        exact eq
      rw [if_neg a,if_neg a]
      by_cases b : many h r
      · rw [if_pos b,if_pos b]
        have ex := expand x h r (feed x e ts) 0 ((r+h.v-1)/h.v+1) (by omega)
        rw [applyN] at ex
        rw [ex]
        apply terms_eq
        intro l hl
        exact ih ts l (fun f hf => pos f (List.mem_cons_of_mem _ hf)) (by omega)
      rw [if_neg b,if_neg b]

theorem depth (x : Mode) (e : Rows) (fs : List Level) (r : Nat)
    (pos : ∀ f ∈ fs, 0 < f.v) (len : fs.length ≤ 8) (hr : r ≤ 512) :
    cook x e 521 fs r = out x e fs r :=
  cook_eq x e _ _ _ pos (by omega)

end WarmCook2752
