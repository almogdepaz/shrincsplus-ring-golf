import WarmRep2752
import WarmBound2752

namespace WarmChoice2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmClip2752 WarmPush2752
open WarmPacked2752 WarmExtent2752 WarmRep2752
open WarmAction2752 (price Kernel Reader)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def machine (g : Layout) (x : Mode) (trim : Nat → Nat → Nat) : Kernel :=
  ⟨packedPush g x,trim⟩

def atR (u : Family) (r : Nat) : Rows := fun n => u n r

def lookup (g : Layout) (u : Family) : Reader :=
  fun r d => render g (sliced g (atR u r)) d

def AllSafe (g : Layout) (D : Nat) (fs : List Level) :=
  ∀ f ∈ fs, ∀ n < D, Safe g f n

def combined (x : Mode) (u : Family) (r : Nat) (fs : List Level) : Rows
  | 0 => zero
  | n+1 => choices x (u n) n r fs

def sum (g : Layout) (x : Mode) (u : Family) (r d : Nat) (fs : List Level) :=
  (fs.map fun f => packedPush g x f d (lookup g u (r-f.v) d) * price r f.v).sum

variable {g : Layout} {x : Mode} {D : Nat} {fs : List Level}

theorem choice_rep {d r : Nat} {u : Family} (hg : Positive g) (hx : 12 ≤ x.pad)
    (safe : AllSafe g D fs) (hd : d < D) (hr : r ≤ 512)
    (ext : Within false u) (fit : ∀ t ≤ 512, Small g d (atR u t)) :
    Rep g (d+1) (sum g x u r d fs) (combined x u r fs) := by
  induction fs with
  | nil =>
    refine change_rows (u := fun _ => zero) empty ?_
    intro n _
    cases n <;> rfl
  | cons f fs ih =>
    have tail := ih (fun a ha => safe a (List.mem_cons_of_mem _ ha))
    have h := lifted (f := f) hg hx
      (fun n hn => safe f (by simp) n (Nat.lt_of_le_of_lt hn hd))
      (fit (r-f.v) (by omega)) (fun n _ => ext n _)
    refine change_rows (plus (WarmRep2752.times (price r f.v) h) tail) ?_
    intro n _
    cases n with
    | zero =>
      funext s i
      simp [combined,Inc,scale,add,zero]
    | succ n => rfl

theorem raw_ext (x : Mode) (fs : List Level) : Within false (raw x fs) :=
  raw_fit x (fun _ _ h => by cases h)

theorem raw_small (h : Bounded g x fs D) {d : Nat} (hd : d ≤ D) :
    ∀ r ≤ 512, Small g d (atR (raw x fs) r) :=
  fun r hr n hn => h r n hr (Nat.le_trans hn hd)

theorem raw_choice {h : Level} {ts : List Level} {r : Nat}
    (hr : 0 < r) (a : WarmPath2752.single h r) :
    combined x (raw x (h::ts)) r (h::ts) = atR (raw x (h::ts)) r := by
  funext n
  have hp : r ≠ 0 := by omega
  cases n with
  | zero =>
    simp only [combined, atR, raw, level, pick, if_neg hp, if_pos a]
    exact (choices_zero _ _ _ _ _ (fun _ _ => rfl)).symm
  | succ n =>
    simp only [combined, atR, raw, level, pick, if_neg hp, if_pos a, Nat.add_sub_cancel]

theorem choice {trim : Nat → Nat → Nat} {h : Level} {ts : List Level} {r d : Nat}
    (hg : Positive g) (hx : 12 ≤ x.pad) (law : MaskLaw g trim)
    (safe : AllSafe g D (h::ts)) (fit : Bounded g x (h::ts) D)
    (hp : 0 < r) (hr : r ≤ 512) (hd : d ≤ D) (hl : live (h::ts) d r)
    (a : WarmPath2752.single h r) :
    trim d (sum g x (raw x (h::ts)) r (d-1) (h::ts)) =
      lookup g (raw x (h::ts)) r d := by
  rw [live_cons h ts d r (by omega) hr, if_pos a] at hl
  cases d with
  | zero => have := hl.1; omega
  | succ d =>
    have p := choice_rep hg hx safe hd hr (raw_ext x (h::ts)) (raw_small fit (by omega))
    rw [raw_choice hp a] at p
    exact finish law p (raw_small fit hd r hr)

end WarmChoice2752
