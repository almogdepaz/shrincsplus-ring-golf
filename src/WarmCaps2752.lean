import Init

namespace WarmCaps2752
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option Elab.async false

def limit (word n w : Nat) := min w ((word >>> (16*n)) % 4096)

def window (word q : Nat) : Nat → Nat → Nat
  | 0,w => limit word 0 w
  | n+1,w => if w ≤ 1024 then
      min (limit word (n+1) w) ((q + window word q n (2*w))/2)
    else limit word (n+1) w

def start (word q slot count : Nat) (far : Bool) :=
  let w := if far then 256 else 512
  w - window word q (7-slot) w - 2*q - count*((2 <<< slot)-2)

def loss (t n : Nat) :=
  let d := (t-1)%4
  let j := if t ≤ 34 then 8 else
    min 7 (8-d+(if n ≤ 10 then 1 else 0)+(if n ≤ 5 then 1 else 0))
  1 <<< (9-j)

def invoice (word q t n : Nat) :=
  let d := (t-1)%4
  let residual := if t ≤ 34 then (window word q (35-t) 1024+1)/2
    else if t = 35 then window word q 1 512 else 0
  let a := loss t n
  512-residual-q*a-n*((2 <<< d)-a)

def least (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => min (least f n) (f (n+1))

def rear (word q slot count : Nat) := least (invoice word q (slot+25)) count

theorem window_le (word q n w : Nat) : window word q n w ≤ w := by
  cases n with
  | zero => exact Nat.min_le_left _ _
  | succ n => unfold window limit; split <;> omega

theorem start_le (word q slot count : Nat) (far : Bool) : start word q slot count far ≤ 512 := by
  cases far <;> simp [start] <;> omega

theorem start_anti (word q slot : Nat) {k n : Nat} (far : Bool) (h : k ≤ n) :
    start word q slot n far ≤ start word q slot k far :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

theorem invoice_le (word q t n : Nat) : invoice word q t n ≤ 512 := by
  unfold invoice
  dsimp only
  omega

theorem least_le (f : Nat → Nat) (n i : Nat) (hi : i ≤ n) : least f n ≤ f i := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    rw [least]
    by_cases h : i = n+1
    · rw [h]; exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

theorem attained (f : Nat → Nat) (n : Nat) : ∃ i ≤ n, least f n = f i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨i,hi,e⟩ := ih
    rw [least,e]
    by_cases h : f i ≤ f (n+1)
    · exact ⟨i,by omega,Nat.min_eq_left h⟩
    exact ⟨n+1,Nat.le_refl _,Nat.min_eq_right (by omega)⟩

theorem rear_le (word q slot count : Nat) : rear word q slot count ≤ 512 :=
  Nat.le_trans (least_le _ count 0 (Nat.zero_le _)) (invoice_le _ _ _ _)

theorem loss_mono (t : Nat) {i n : Nat} (h : i ≤ n) : loss t i ≤ loss t n := by
  simp only [loss, Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.pow_le_pow_right (by decide)
  (repeat' split) <;> omega

theorem charge_mono {q i n a b : Nat} (m : Nat) (hi : i ≤ n) (hn : n ≤ q) (hab : a ≤ b) :
    q*a+i*(m-a) ≤ q*b+n*(m-b) := by
  have s : m-a ≤ (b-a)+(m-b) := by omega
  have v := Nat.mul_le_mul_left i s
  rw [Nat.mul_add] at v
  have u := Nat.mul_le_mul_right (b-a) (Nat.le_trans hi hn)
  have w := Nat.mul_le_mul_right (m-b) hi
  have eq : q*a+q*(b-a) = q*b := by rw [← Nat.mul_add,Nat.add_sub_of_le hab]
  omega

theorem invoice_anti (word t : Nat) {q i n : Nat} (h : i ≤ n) (hn : n ≤ q) :
    invoice word q t n ≤ invoice word q t i := by
  simp only [invoice,Nat.sub_sub,Nat.add_assoc]
  exact Nat.sub_le_sub_left (Nat.add_le_add (Nat.le_refl _)
    (charge_mono _ h hn (loss_mono t h))) _

theorem last (word slot : Nat) {q count : Nat} (h : count ≤ q) :
    rear word q slot count = invoice word q (slot+25) count := by
  apply Nat.le_antisymm
  · exact least_le _ count count (Nat.le_refl _)
  obtain ⟨i,hi,e⟩ := attained (invoice word q (slot+25)) count
  rw [rear,e]
  exact invoice_anti _ _ hi h

end WarmCaps2752
