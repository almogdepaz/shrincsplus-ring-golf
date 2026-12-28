import WarmFusion2752

namespace WarmForward2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmExtent2752 WarmSheet2752
open WarmAxis2752 WarmRect2752 WarmPush2752 WarmFeed2752
open WarmRep2752 (Inc)
open WarmTotal2752 (padding)
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option Elab.async false

def Wide (g : Layout) (D : Nat) (f : Level) :=
  D < g.cols ∧ (D < g.rows ∨ (g.flipS = false ∧ f.c = 0 ∧ f.e = 0))

def coeff (g : Layout) (u : Rows) (n : Nat) := rect g (turn g n (u n))
def eval (g : Layout) (u : Rows) (d : Nat) := encode (plane g) (coeff g u) (d+1)
def radix (g : Layout) := 2^plane g

variable {g : Layout} {D n d : Nat} {u : Rows} {f : Level}

theorem advance (x : Mode) (w : Wide g D f) (hn : n < D) (hu : Fits false n (u n)) :
    coeff g (Inc x f u) (n+1) = mix g f (padding x n) * coeff g u n := by
  have hi : ∀ s, turn g n (u n) s (g.cols-1) = 0 := by
    intro s
    have e : ¬g.cols-1 ≤ n := by have := w.1; omega
    simp [turn,orient,e]
  have edge : D < g.rows → ∀ i, turn g n (u n) (g.rows-1) i = 0 := by
    intro lt i
    have e : ¬g.rows-1 ≤ n := by omega
    simp [turn,orient,e]
  have lo : g.flipS = true → ∀ i, turn g n (u n) (g.rows-1) i = 0 := by
    intro a
    exact edge (w.2.resolve_right (fun b => by simp [a] at b))
  have up : max f.c (padding x n*f.e) ≠ 0 → ∀ i, turn g n (u n) (g.rows-1) i = 0 := by
    intro a
    exact edge (w.2.resolve_right (fun b => a (by simp [b.2.1,b.2.2])))
  have high : f.e ≠ 0 → ∀ i, turn g n (u n) (g.rows-1) i = 0 := by
    intro a
    exact edge (w.2.resolve_right (fun b => a b.2.2))
  rw [coeff,Inc,turn_push g x f hu]
  simp only [stencil,rect_add,mix,Nat.add_mul,coeff]
  rw [single_cell _ _ _ _ _ (fun a _ => lo a) hi,
      single_cell _ _ _ _ _ (fun a _ => lo a) hi,
      single_cell _ _ _ _ _ (fun _ => up) hi,
      single_cell _ _ _ _ _ (fun _ => high) hi]

theorem coeff_blank (g : Layout) (n : Nat) : rect g (turn g n zero) = 0 := by
  have z : turn g n zero = zero := by funext s i; simp [turn,orient,zero]
  rw [z,rect_eq]
  unfold WarmClip2752.flat zero
  exact blank _ _

theorem initial (g : Layout) (u : Rows) : eval g u 0 = coeff g u 0 := by
  simp [eval, encode]

theorem next (g : Layout) (u : Rows) (n : Nat) :
    eval g u (n+1) = eval g u n + coeff g u (n+1)*radix g^(n+1) := by
  unfold eval radix
  rw [encode,Nat.pow_mul]

theorem plus_eval (g : Layout) (u v : Rows) (d : Nat) :
    eval g (plus u v) d = eval g u d + eval g v d := by
  unfold eval coeff plus
  simp only [turn_add,rect_add,encode_add]

theorem times_eval (g : Layout) (k : Nat) (u : Rows) (d : Nat) :
    eval g (times k u) d = k*eval g u d := by
  unfold eval coeff times
  simp only [turn_scale,rect_scale,encode_scale]

theorem zero_eval (g : Layout) (d : Nat) : eval g zeros d = 0 := by
  unfold eval coeff zeros
  simp only [coeff_blank,WarmSheet2752.blank]

theorem constant (g : Layout) (x : Mode) (f : Level) (u : Rows) :
    eval g (Inc x f u) 0 = 0 := by rw [initial,coeff,Inc,coeff_blank]

def ordinary (x : Mode) : Mode := ⟨x.pad,false⟩

theorem push_step (x : Mode) (w : Wide g D f) (hd : d < D)
    (hu : ∀ n ≤ d, Fits false n (u n)) :
    eval g (Inc x f u) (d+1) + radix g * mix g f x.pad * eval g u 0 =
      radix g * mix g f (padding x 0) * eval g u 0 + radix g * mix g f x.pad * eval g u d := by
  induction d with
  | zero =>
    rw [next,constant,Nat.zero_add,advance x w hd (hu _ (Nat.le_refl _)),Nat.pow_one,initial]
    ac_rfl
  | succ d ih =>
    have step := ih (by omega) (fun n hn => hu n (by omega))
    have e : padding x (d+1) = x.pad := by simp [padding]
    rw [next,advance x w hd (hu _ (Nat.le_refl _)),e, Nat.add_right_comm,
      step, next g u d,Nat.mul_add (radix g * mix g f x.pad), Nat.pow_succ (radix g) (d+1)]
    ac_rfl

theorem ordinary_step (x : Mode) (w : Wide g D f) (hd : d < D)
    (hu : ∀ n ≤ d, Fits false n (u n)) :
    eval g (Inc (ordinary x) f u) (d+1) = radix g * mix g f x.pad * eval g u d := by
  have t := push_step (ordinary x) w hd hu
  simp only [padding,ordinary,Bool.false_eq_true,false_and,if_false] at t
  rw [Nat.add_comm] at t
  exact Nat.add_left_cancel t

end WarmForward2752
