import Uniform2754IncompleteSideRootBound
/-!
A packed side sweep over a window of stops.

`Wide.sweep` packs every stop into one vector, with the digit of stop `s` at endpoint `r` at
distance `s - r`, so its rows shift by one distance per endpoint and a full vector holds all
2048 stops.  Here a vector holds only the stops of a window, each at a fixed digit, so rows are
collected without a shift (`collect 0`) and the seed depends on the endpoint: `seed r` carries
the unit at the digit of the stop `r` (zero when `r` is outside the window).  One theorem can
check a whole sweep from the empty frame, so no intermediate frame is stored.

`Win.Lane` is one stop of the window in one lane, with digit `index`.  Its obligations
`Win.Lane.Valid` are those of `Wide.Lane.Valid` with the fixed digit, and `firstRoot` and
`secondRoot` bound the scalar side `evaluate start f gap stop scale` by the digit of the two
outputs of the swept frame.
-/
namespace Uniform2754.SideEval.Wide.Win

def advance (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool) (seed : Nat → Nat)
    (gap r : Nat) (s : Frame) : Frame :=
  let live := insertEnd (r+1) (prices (cost (r+1)) s.1 (seed (r+1))) (trim (r+gap) s.2.1)
  let lower := if r = 0 then 0 else start r - gap + gap + 1
  let row := collect 0 r lower (r+gap) live
  (row,live,s.2.2 && fits r (seed r + tally 0 row))

def sweep (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool) (seed : Nat → Nat)
    (gap last : Nat) : Nat → Frame
  | 0 => emptyFrame
  | k+1 => advance cost fits seed gap (last-(k+1)) (sweep cost fits seed gap last k)

/-- The two outputs after the last endpoint: with and without the age-zero endpoint. -/
def roots (seed : Nat → Nat) (gap : Nat) (s : Frame) : Nat × Nat :=
  let rest := s.2.1.filter fun e => e.1 != 1024
  (seed 0 + tally 0 s.1,seed 0 + tally 0 (collect 0 0 0 gap rest))

theorem collectedZero (w B r lo hi : Nat) (xs : Live)
    (h : ∀ u ∈ xs, lo ≤ start u.1 → Below w B (lookup hi u.2)) :
    Limited w B (collect 0 r lo hi xs) := by
  induction xs with
  | nil => simp [Limited,collect]
  | cons u xs ih =>
    obtain ⟨b,z⟩ := u
    rw [collect,bleIf]
    split
    · rename_i le
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · change Below w B (lookup hi z <<< ((b-r)*0))
        rw [Nat.mul_zero,Nat.shiftLeft_zero]
        exact h (b,z) (by simp) le
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) e he
    simp [Limited]

/-- One stop of the window in one lane. -/
structure Lane where
  w : Nat
  index : Nat
  last : Nat
  stop : Nat
  gap : Nat
  scale : Nat
  seed : Nat → Nat
  B : Nat
  U : Nat
  cost : Nat → Nat → Nat
  fits : Nat → Nat → Bool
  f : Nat → Nat → Nat

namespace Lane
def floorAt (p : Lane) (r : Nat) :=
  if r = 0 then 0 else start r - p.gap + p.gap + 1
def read (p : Lane) (r a : Nat) :=
  (original p.f p.gap p.stop p.scale r).row.read a
def charge (p : Lane) (b q : Nat) := p.f b (p.read b (q+1))
def row (p : Lane) (r : Nat) := sweep p.cost p.fits p.seed p.gap p.last (p.last-r)

structure Valid (p : Lane) : Prop where
  small : p.last < 2048
  stop : p.stop ≤ p.last
  pos : 0 < p.B
  space : (p.last+1)*p.B ≤ 2^p.w
  base : ∀ r, Below p.w p.B (p.seed r)
  unit : p.scale ≤ digit p.w p.index (p.seed p.stop)
  init : p.fits p.last (p.seed p.last) = true
  bound : ∀ b ≤ p.last, ∀ z, p.fits b z = true → Below p.w p.U z
  narrow : ∀ b ≤ p.last, ∀ x y, x ≤ y → Below p.w p.U x →
    p.fits b y = true → p.fits b x = true
  size : ∀ b, 0 < b → b ≤ p.last → ∀ z, p.fits b z = true →
    Below p.w p.B (p.cost b z)
  covers : ∀ b, 0 < b → b ≤ p.stop → ∀ z, p.fits b z = true →
    ∀ v, v ≤ digit p.w p.index z → p.f b v ≤ digit p.w p.index (p.cost b z)

def Request (p : Lane) (b q : Nat) := start b ≤ q ∧ p.gap ≤ q

structure Active (p : Lane) (r : Nat) (ys : Live) : Prop where
  sorted : Ordered start ys
  len : ys.length ≤ p.last-r
  limited : ∀ u ∈ ys, ∀ q, Below p.w p.B (lookup q u.2)
  found : ∀ b, r < b → b ≤ p.stop → start b ≤ r+p.gap →
    ∃ z, (b,z) ∈ ys ∧ ∀ q, p.Request b q →
      p.charge b q ≤ digit p.w p.index (lookup q z)

structure Ready (p : Lane) (r : Nat) (s : Frame) : Prop where
  active : p.Active r s.2.1
  sorted : Ordered id s.1
  fits : ∀ a, p.fits r (p.seed r+tally a s.1) = true
  covers : r ≤ p.stop → ∀ a, p.floorAt r ≤ a →
    p.read r a ≤ digit p.w p.index (p.seed r+tally a s.1)

variable {p : Lane} {r : Nat} {s : Frame} {ys : Live}

theorem lowerQuery {b : Nat} (q : Nat) (h : p.Request b q) : p.floorAt b ≤ q+1 := by
  unfold floorAt
  obtain ⟨_,_⟩ := h
  split <;> omega

def nextLive (p : Lane) (r : Nat) (s : Frame) :=
  insertEnd (r+1) (prices (p.cost (r+1)) s.1 (p.seed (r+1))) (trim (r+p.gap) s.2.1)

theorem nextActive (ok : p.Valid) (hr : r < p.last) (h : p.Ready (r+1) s) :
    p.Active r (p.nextLive r s) := by
  have t := h.active
  unfold nextLive
  constructor
  · exact orderedInsert _ _ _ (orderedTrim _ _ t.sorted)
  · rw [Wide.Lane.insertLength]
    have := Wide.Lane.trimLength (r+p.gap) s.2.1
    have := t.len
    omega
  · intro u hu q
    rcases (memInsert _ _ _ _).mp hu with rfl | hu
    · dsimp only
      rw [lookupPrices _ h.sorted]
      exact ok.size _ (by omega) hr _ (h.fits _)
    exact t.limited u ((inTrim _ _ _ t.sorted).mp hu).1 q
  · intro b lo hi reach
    by_cases e : b = r+1
    · subst b
      refine ⟨_,(memInsert _ _ _ _).mpr (Or.inl rfl),?_⟩
      intro q req
      rw [lookupPrices _ h.sorted]
      exact ok.covers _ (by omega) hi _ (h.fits _) _
        (h.covers hi _ (lowerQuery q req))
    obtain ⟨z,hz,pay⟩ := t.found b (by omega) hi (by omega)
    exact ⟨z,(memInsert _ _ _ _).mpr (Or.inr
      ((inTrim _ _ _ t.sorted).mpr ⟨hz,reach⟩)),pay⟩

def Covers (p : Lane) (r : Nat) (ys : Live) :=
  ∀ b, r < b → b ≤ p.stop → start b ≤ r+p.gap → 0 < p.charge b (r+p.gap) →
    ∃ z, (b,z) ∈ ys ∧ p.charge b (r+p.gap) ≤ digit p.w p.index (lookup (r+p.gap) z)

theorem Active.covers (h : p.Active r ys) : p.Covers r ys := by
  intro b lo hi reach _
  obtain ⟨z,hz,pay⟩ := h.found b lo hi reach
  exact ⟨z,hz,pay _ ⟨reach,by omega⟩⟩

def items (p : Lane) (r : Nat) (ys : Live) :=
  collect 0 r (p.floorAt r) (r+p.gap) ys

theorem readTotal (ok : p.Valid) (order : Ordered start ys) (len : ys.length ≤ p.last)
    (bound : ∀ e ∈ ys, ∀ q, Below p.w p.B (lookup q e.2))
    (a i : Nat) (ha : p.floorAt r ≤ a) :
    digit p.w i (p.seed r+tally a (p.items r ys)) =
      digit p.w i (p.seed r) + total (contribution p.w i 0 r a (r+p.gap)) ys := by
  have limit := collectedZero p.w p.B r (p.floorAt r) (r+p.gap) ys
    (fun e he _ => bound e he _)
  have slots : (p.items r ys).length ≤ p.last :=
    Nat.le_trans (collectedLength _ _ _ _ _) len
  have room := Nat.le_trans (Nat.mul_le_mul_right p.B (Nat.succ_le_succ slots)) ok.space
  rw [items,readDigits a i limit (ok.base r) room,collectedTotal _ _ _ _ _ _ _ _ order ha]

theorem readCover (ok : p.Valid) (order : Ordered start ys) (len : ys.length ≤ p.last)
    (bound : ∀ e ∈ ys, ∀ q, Below p.w p.B (lookup q e.2))
    (cover : p.Covers r ys) (hr : r ≤ p.stop) (a : Nat) (ha : p.floorAt r ≤ a) :
    p.read r a ≤ digit p.w p.index (p.seed r+tally a (p.items r ys)) := by
  rw [readTotal ok order len bound a _ ha]
  by_cases e : r = p.stop
  · subst r
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    simpa [read,original,stateAt,build,Row.read,tally] using ok.unit
  unfold read
  rw [originalValue _ _ _ _ _ _ (by omega)]
  obtain ⟨unique,mem⟩ := originalList p.f p.gap p.stop p.scale r hr
  refine Nat.le_trans (dominated Prod.fst _ Prod.fst _ _ _ unique ?_) (Nat.le_add_left _ _)
  intro u hu pos
  obtain ⟨lo,hi,reach,row⟩ := mem u hu
  have le : a ≤ start u.1 := by
    by_cases h : a ≤ start u.1
    · exact h
    simp [scalarTerm,h] at pos
  have eq : scalarTerm p.f p.gap r a u = p.charge u.1 (r+p.gap) := by
    rw [scalarTerm,if_pos le,row]
    rfl
  rw [eq] at pos ⊢
  obtain ⟨z,hz,pay⟩ := cover _ lo hi reach pos
  refine ⟨(u.1,z),hz,rfl,?_⟩
  simp only [contribution,if_pos le,Nat.mul_zero,Nat.shiftLeft_zero]
  exact pay

theorem initialReady (ok : p.Valid) : p.Ready p.last emptyFrame := by
  have empty : p.Active p.last [] := by
    constructor
    · simp [Ordered]
    · simp
    · simp
    intro b lo hi
    have := ok.stop
    omega
  refine ⟨empty,by simp [emptyFrame,Ordered],?_,?_⟩
  · intro a
    simpa [emptyFrame,tally] using ok.init
  intro hr a ha
  exact readCover ok empty.sorted (by simp) empty.limited empty.covers hr a ha

def tick (p : Lane) (r : Nat) (s : Frame) := advance p.cost p.fits p.seed p.gap r s

theorem nextReady (ok : p.Valid) (hr : r < p.last) (h : p.Ready (r+1) s)
    (pass : (p.tick r s).2.2 = true) : p.Ready r (p.tick r s) := by
  have live := nextActive ok hr h
  have len : (p.nextLive r s).length ≤ p.last := Nat.le_trans live.len (Nat.sub_le _ _)
  refine ⟨live,(collectOrdered _ _ _ _ _ live.sorted).1,?_,?_⟩
  · intro a
    have full : p.fits r (p.seed r+tally 0 (p.items r (p.nextLive r s))) = true :=
      (Bool.and_eq_true _ _ |>.mp pass).2
    have lim : Limited p.w p.B (p.items r (p.nextLive r s)) :=
      collectedZero _ _ _ _ _ _ (fun e he _ => live.limited e he _)
    have slots : (p.items r (p.nextLive r s)).length ≤ p.last :=
      Nat.le_trans (collectedLength _ _ _ _ _) len
    have room := Nat.le_trans (Nat.mul_le_mul_right p.B (Nat.succ_le_succ slots)) ok.space
    have sub := passed a lim (ok.base r) room (ok.bound r (Nat.le_of_lt hr) _ full)
    exact ok.narrow r (Nat.le_of_lt hr) _ _ (Nat.add_le_add_left (tallyMono _ _) _) sub full
  intro small a ha
  exact readCover ok live.sorted len live.limited live.covers small a ha

theorem nextRow (hr : r < p.last) : p.row r = p.tick r (p.row (r+1)) := by
  unfold row tick
  rw [show p.last-r = p.last-(r+1)+1 by omega,sweep,
    show p.last-(p.last-(r+1)+1) = r by omega]

theorem rowReady (ok : p.Valid) (hr : r ≤ p.last) (pass : (p.row r).2.2 = true) :
    p.Ready r (p.row r) := by
  induction eq : p.last-r generalizing r with
  | zero =>
    have e : r = p.last := by omega
    subst r
    simpa [row,sweep] using initialReady ok
  | succ k ih =>
    have lo : r < p.last := by omega
    have e : p.row r = p.tick r (p.row (r+1)) := nextRow lo
    rw [e] at pass ⊢
    have prev : (p.row (r+1)).2.2 = true := (Bool.and_eq_true _ _ |>.mp pass).1
    exact nextReady ok lo (ih (r := r+1) lo prev (by omega)) pass

/-- The swept frame of the window passes its row guards. -/
def checked (p : Lane) := (p.row 0).2.2 = true

def outputs (p : Lane) := roots p.seed p.gap (p.row 0)

theorem firstRoot (ok : p.Valid) (done : p.checked) :
    evaluate start p.f p.gap p.stop p.scale ≤ digit p.w p.index p.outputs.1 := by
  have ready := rowReady ok (Nat.zero_le _) done
  exact ready.covers (Nat.zero_le _) 0 (by simp [floorAt])

theorem secondRoot (ok : p.Valid) (done : p.checked) (unused : ∀ v, p.f 1024 v = 0) :
    evaluate start p.f p.gap p.stop p.scale ≤ digit p.w p.index p.outputs.2 := by
  have ready := rowReady ok (Nat.zero_le _) done
  let ys := (p.row 0).2.1.filter fun u => u.1 != 1024
  have sub : ys.Sublist (p.row 0).2.1 := List.filter_sublist
  have ord : Ordered start ys := ready.active.sorted.sublist sub
  have len : ys.length ≤ p.last := Nat.le_trans sub.length_le ready.active.len
  have bd (u) (hu : u ∈ ys) := ready.active.limited u (sub.subset hu)
  have cover : p.Covers 0 ys := by
    intro b lo hi reach pos
    obtain ⟨z,hz,pay⟩ := ready.active.covers b lo hi reach pos
    have ne : b ≠ 1024 := by
      intro eq
      subst b
      simp [charge,unused] at pos
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [ne]⟩,pay⟩
  have h := readCover ok ord len bd cover (Nat.zero_le _) 0 (by simp [floorAt])
  simpa [read,original,stateAt,evaluate,outputs,roots,items,floorAt,ys] using h

#print axioms firstRoot
#print axioms secondRoot
end Lane
end Uniform2754.SideEval.Wide.Win
