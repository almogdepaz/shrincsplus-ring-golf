import WarmFusion2752

namespace WarmShare2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmChoice2752
open WarmRep2752 (Inc)
open WarmFeed2752 WarmFusion2752 WarmExtent2752
open WarmTotal2752 (padding)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def signature (x : Mode) (f : Level) (n : Nat) :=
  (max f.a (padding x n*f.b), max f.c (padding x n*f.e))

def same (x y : Mode) (fs : List Level) :=
  fs.all fun f => signature x f 0 == signature y f 0 && signature x f 1 == signature y f 1

def Equal : Rel := fun d a b _ => ∀ n ≤ d, a n = b n

variable {x y : Mode} {fs : List Level}

theorem signature_eq (ok : same x y fs = true) {f : Level} (hf : f ∈ fs) (n : Nat) :
    signature x f n = signature y f n := by
  have h := List.all_eq_true.mp ok f hf
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  cases n with
  | zero => exact h.1
  | succ n => simpa [signature,padding] using h.2

theorem push_eq (ok : same x y fs = true) {f : Level} (hf : f ∈ fs) (n : Nat) (u : Row) :
    push x f n u = push y f n u := by
  have h := signature_eq ok hf n
  simp only [signature, Prod.mk.injEq] at h
  rw [WarmTotal2752.decompose,WarmTotal2752.decompose,h.1,h.2]

theorem equal_laws (ok : same x y fs = true) (D : Nat) : Laws Equal x y x D fs where
  zero _ _ _ _ := rfl
  add h k n hn := congrArg (fun z => add z _) (h n hn) |>.trans (congrArg (add _) (k n hn))
  scale m {_ _ _ _} h n hn := congrArg (scale m) (h n hn)
  base _ _ _ _ _ n hn := by rw [show n = 0 by omega]; rfl
  step f hf {_ _ _ _} hd h n hn := by
    cases n with
    | zero => rfl
    | succ n => rw [Inc,Inc,h n (by omega),push_eq ok hf]

theorem share (ok : same x y fs = true) (r n : Nat) :
    raw x fs n r = raw y fs n r := by
  have st : ∀ k ≤ n, Equal k unit unit unit := fun _ _ _ _ => rfl
  have h := fusion (equal_laws ok n) st n (Nat.le_refl _) r n (Nat.le_refl _)
  rw [feed_unit,feed_unit] at h
  exact h

def Inside (front : Bool) : Rel := fun d a _ _ => ∀ n ≤ d, Fits front n (a n)

theorem inside_laws (front : Bool) (D : Nat) (hf : ∀ f ∈ fs, Allowed front f) :
    Laws (Inside front) x x x D fs where
  zero _ _ _ _ := blank
  add h k n hn := WarmExtent2752.sum (h n hn) (k n hn)
  scale m {_ _ _ _} h n hn := scalar m (h n hn)
  base _ _ _ _ _ n hn := by rw [show n = 0 by omega]; exact blank
  step f h {_ _ _ _} _ p n hn := by
    cases n with
    | zero => exact blank
    | succ n => exact step x (hf f h) (p n (by omega))

theorem within {front : Bool} {a : Rows} (hf : ∀ f ∈ fs, Allowed front f)
    (ha : ∀ n, Fits front n (a n)) : Within front (feed x a fs) := by
  intro n r
  have st : ∀ k ≤ n, Inside front k a a a := fun _ _ i _ => ha i
  exact fusion (inside_laws (x := x) front n hf) st n (Nat.le_refl _) r n (Nat.le_refl _)

end WarmShare2752
