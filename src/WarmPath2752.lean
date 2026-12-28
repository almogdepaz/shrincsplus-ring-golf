import WarmDemand2752

namespace WarmPath2752
open WarmDemand2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev single (h : Level) (r : Nat) := h.policy.testBit (index r) = true
abbrev many (h : Level) (r : Nat) := (h.policy >>> 1).testBit (index r) = true

inductive Path : List Level → Nat → Nat → Prop where
  | unit (fs) : Path fs 0 0
  | stop {h ts r} (hp : r ≠ 0) (a : ¬single h r) (b : ¬many h r) :
      Path (h::ts) r 0
  | step {h ts r n} (hp : r ≠ 0) (a : single h r) (f : Level) (hf : f ∈ h::ts)
      (child : Path (h::ts) (r-f.v) n) : Path (h::ts) r (n+1)
  | series {h ts r n} (hp : r ≠ 0) (a : ¬single h r) (b : many h r) (j : Nat)
      (child : Path ts (r-j*h.v) n) : Path (h::ts) r (n+j)

theorem of_path {fs : List Level} {r n d : Nat} (path : Path fs r n)
    (hr : r ≤ 512) (hd : n ≤ d) : live fs d r := by
  induction path generalizing d with
  | unit => exact Or.inl rfl
  | @stop h ts r hp a b =>
    rw [live_cons h ts d r hp hr, if_neg a, if_neg b]
    trivial
  | @step h ts r n hp a f hf _ ih =>
    rw [live_cons h ts d r hp hr, if_pos a]
    exact ⟨by omega, f, hf, ih (by omega) (by omega)⟩
  | @series h ts r n hp a b j _ ih =>
    rw [live_cons h ts d r hp hr, if_neg a, if_pos b]
    exact ⟨j, by omega, ih (by omega) (by omega)⟩

theorem has_path (fs : List Level) (d r : Nat) (hr : r ≤ 512) (hl : live fs d r) :
    ∃ n ≤ d, Path fs r n := by
  induction fs generalizing d r with
  | nil =>
    have e : r = 0 := by simpa [live, marked, support] using hl
    subst r
    exact ⟨0, Nat.zero_le d, .unit []⟩
  | cons h ts ih =>
    induction d generalizing r with
    | zero =>
      by_cases hp : r = 0
      · subst r
        exact ⟨0, Nat.zero_le _, .unit _⟩
      rw [live_cons h ts 0 r hp hr] at hl
      by_cases a : single h r
      · rw [if_pos a] at hl
        exact False.elim (Nat.lt_irrefl _ hl.1)
      rw [if_neg a] at hl
      by_cases b : many h r
      · rw [if_pos b] at hl
        obtain ⟨j, hj, livej⟩ := hl
        obtain ⟨n, hn, path⟩ := ih (0-j) (r-j*h.v) (by omega) livej
        exact ⟨n+j, by omega, .series hp a b j path⟩
      exact ⟨0, Nat.zero_le _, .stop hp a b⟩
    | succ d smaller =>
      by_cases hp : r = 0
      · subst r
        exact ⟨0, Nat.zero_le _, .unit _⟩
      rw [live_cons h ts (d+1) r hp hr] at hl
      by_cases a : single h r
      · rw [if_pos a] at hl
        obtain ⟨_, f, hf, livef⟩ := hl
        obtain ⟨n, hn, path⟩ := smaller (r-f.v) (by omega) livef
        exact ⟨n+1, by omega, .step hp a f hf path⟩
      rw [if_neg a] at hl
      by_cases b : many h r
      · rw [if_pos b] at hl
        obtain ⟨j, hj, livej⟩ := hl
        obtain ⟨n, hn, path⟩ := ih (d+1-j) (r-j*h.v) (by omega) livej
        exact ⟨n+j, by omega, .series hp a b j path⟩
      exact ⟨0, Nat.zero_le _, .stop hp a b⟩

theorem mono {fs : List Level} {r d k : Nat} (hr : r ≤ 512) (hd : d ≤ k)
    (hl : live fs d r) : live fs k r := by
  obtain ⟨n, hn, path⟩ := has_path fs d r hr hl
  exact of_path path hr (Nat.le_trans hn hd)

theorem vanishes {fs : List Level} {r d n x : Nat} (hr : r ≤ 512) (hn : n ≤ d)
    (dead : ¬live fs d r) (witness : 0 < x → Path fs r n) : x = 0 := by
  by_cases hp : 0 < x
  · exact False.elim (dead (of_path (witness hp) hr hn))
  omega

end WarmPath2752
