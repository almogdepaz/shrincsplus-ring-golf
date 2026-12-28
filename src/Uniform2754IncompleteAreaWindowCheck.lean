import Uniform2754IncompleteSideBatch
import Uniform2754IncompleteSideWindow
import Uniform2754IncompleteAreaWidePack
/-!
The area sides on a window of stops.

`Win.Area` is one window: `k` stops from `s0`, `t` lanes, each lane with its own coefficients
`I l` and `E l` and its own first level `m l`.  Its distance bank `bank j` holds, at digit `d·t+l`, the area units of lane `l` at
distance `d` for level `j`.  At the endpoint `e` the window reads the slice of the bank whose digit
for stop `y` sits at distance `y - e` (zero below the endpoint), masks the row to the lanes active at the
level of `e` (`m l ≤ j`), multiplies it digitwise into the row with the plane product, and rounds `c₁·v + c₂·v·U` up by `2^shift`, where `c₁` and `c₂` round
the basic price `a₁/a₂` and `a₁/(a₂·Q)` up.  The bank is stored less a per-level offset
`base0 j`, so the plane product runs over the few bits of `U - base0 j` and the offset is one scalar
multiplication.  `Grid` collects the checks that keep every digit in
range.  This module is the computable part, light to import; `areaSideLe` in
`Uniform2754IncompleteAreaWindow` bounds `areaSide` for every lane and stop of the window by a
digit of the outputs, given the one Boolean `check`.
-/
namespace Uniform2754.SideEval.Wide.Win

structure Area where
  w : ℕ
  t : ℕ
  k : ℕ
  s0 : ℕ
  L : ℕ
  h : ℕ
  m : ℕ → ℕ
  p : ℕ
  Q : ℕ
  I : ℕ → ℕ → ℕ → ℕ
  E : ℕ → ℕ → ℕ → ℕ
  bits : ℕ
  work : ℕ
  len : ℕ
  shift : ℕ
  base0 : ℕ → ℕ

namespace Area
variable (b : Area)

def last := b.s0+b.k-1
def size := b.k*b.t
def scale := 2^b.bits

def stack (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => stack j l + (areaBank (b.t*b.w) 2048 b.L (b.I l) (b.E l) j b.h <<< (l*b.w))

def bank (j : ℕ) := b.stack j b.t

/-- The bank of level `j` less its offset `base0 j` in every digit. -/
def delta (j : ℕ) := b.bank j - b.base0 j*ones b.w (2048*b.t)

/-- `delta`, selected by a literal match so that the kernel computes each level once and shares it
between endpoints. -/
def deltaAt (j : ℕ) : ℕ :=
  match j with
  | 0 => b.delta 0
  | 1 => b.delta 1
  | 2 => b.delta 2
  | 3 => b.delta 3
  | 4 => b.delta 4
  | 5 => b.delta 5
  | 6 => b.delta 6
  | 7 => b.delta 7
  | 8 => b.delta 8
  | 9 => b.delta 9
  | _ => b.delta 10

theorem deltaAtEq {j : ℕ} (hj : j ≤ 10) : b.deltaAt j = b.delta j := by
  interval_cases j <;> rfl

/-- All ones in the digits of the lanes active at level `j`, zero in the others. -/
def mask (j : ℕ) := vec b.w b.size (fun i => if b.m (i % b.t) ≤ j then 2^b.w - 1 else 0)

/-- `mask`, selected by a literal match as `deltaAt` is. -/
def maskAt (j : ℕ) : ℕ :=
  match j with
  | 0 => b.mask 0
  | 1 => b.mask 1
  | 2 => b.mask 2
  | 3 => b.mask 3
  | 4 => b.mask 4
  | 5 => b.mask 5
  | 6 => b.mask 6
  | 7 => b.mask 7
  | 8 => b.mask 8
  | 9 => b.mask 9
  | _ => b.mask 10

theorem maskAtEq {j : ℕ} (hj : j ≤ 10) : b.maskAt j = b.mask j := by
  interval_cases j <;> rfl

def slice (e j : ℕ) :=
  ((b.deltaAt j <<< (2048*b.t*b.w)) >>> ((b.s0+2048-e)*b.t*b.w)) % 2^(b.size*b.w)

def fits (_ z : ℕ) := guard b.w b.size b.work z

def coef (e : ℕ) : ℕ × ℕ :=
  let a := base (decode e).1 (decode e).2 b.p
  (upward (a.1*2^b.shift) a.2,upward (a.1*2^b.shift) (a.2*b.Q))

def cost (e v : ℕ) :=
  let u := v &&& b.maskAt (decode e).1
  roundUp b.w b.size (b.work+10) b.shift
    ((b.coef e).1*u + (b.coef e).2*(b.base0 (decode e).1*u +
      product b.w b.size b.work (b.slice e (decode e).1) u 0 b.len))

def seed (r : ℕ) :=
  if b.s0 ≤ r ∧ r < b.s0+b.k then (b.scale*ones b.w b.t) <<< ((r-b.s0)*b.t*b.w) else 0

def verdict (b : Area) (gap A B : ℕ) (s : Frame) : Bool :=
  s.2.2 && Nat.beq (roots b.seed gap s).1 A && Nat.beq (roots b.seed gap s).2 B

/-- One sweep of the window from the empty frame, with its two outputs. -/
def check (b : Area) (gap A B : ℕ) : Bool :=
  b.verdict gap A B (sweep b.cost b.fits b.seed gap b.last b.last)

/-- An upper bound for the area units of one lane at level `j`. -/
def unitBound (L : ℕ) (I E : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => unitBound L I E j i + (L*2^i+1)*(areaQuot j i+1)*(I j i+E j i)

structure Grid : Prop where
  top : b.s0+b.k ≤ 2048
  stops : 0 < b.k
  lanes : 0 < b.t
  pos : 0 < b.L
  Qpos : 0 < b.Q
  layers : ∀ i < b.h, b.L*2^i ≤ 2048
  scale : b.bits < b.work
  room : b.work+21 ≤ b.w
  wide : b.work+10+b.shift ≤ b.w
  bank : b.len ≤ b.w
  units : ∀ l < b.t, ∀ j ≤ 10, unitBound b.L (b.I l) (b.E l) j b.h < 2^b.w
  offset : ∀ j ≤ 10, b.base0 j + 2^b.len ≤ 2^b.w
  delta : ∀ j ≤ 10, guard b.w (2048*b.t) b.len (b.delta j) = true ∧
    b.delta j + b.base0 j*ones b.w (2048*b.t) = b.bank j
  coef : ∀ e < 2048, 0 < e →
    (b.coef e).1 + (b.coef e).2*(b.base0 (decode e).1 + (2^b.len-1)) ≤ 2^(b.shift+10)

variable {b}

theorem checkSplit {gap A B : ℕ} (ok : b.check gap A B = true) :
    let s := sweep b.cost b.fits b.seed gap b.last b.last
    s.2.2 = true ∧ roots b.seed gap s = (A,B) := by
  simp only [check,verdict,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨f,a⟩,c⟩ := ok
  exact ⟨f,Prod.ext a c⟩

theorem digitShr (w i k z : ℕ) : digit w i (z >>> (k*w)) = digit w (i+k) z := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul,add_comm (i*w)]

theorem digitMod (w n z : ℕ) {i : ℕ} (hi : i < n) : digit w i (z % 2^(n*w)) = digit w i z := by
  rw [←vecDigit]
  exact digitVec (fun _ _ => Nat.mod_lt _ (by positivity)) hi

theorem belowMod {w B : ℕ} (pos : 0 < B) {z : ℕ} (h : Below w B z) (n : ℕ) :
    Below w B (z % 2^(n*w)) := by
  intro i
  by_cases hi : i < n
  · rw [digitMod w n z hi]
    exact h i
  rw [digitHigh (Nat.mod_lt _ (by positivity)) (by omega)]
  exact pos

theorem belowShr {w B : ℕ} {z : ℕ} (h : Below w B z) (k : ℕ) : Below w B (z >>> (k*w)) := by
  intro i
  rw [digitShr]
  exact h _

theorem belowZero {w B : ℕ} (pos : 0 < B) : Below w B 0 := by
  intro i
  simp [digit,pos]

end Area
end Uniform2754.SideEval.Wide.Win

