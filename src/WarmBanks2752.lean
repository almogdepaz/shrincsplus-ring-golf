import WarmRepack2752

namespace WarmBanks2752
open WarmChain2752 WarmRaw2752 WarmSheet2752 WarmPass2752
open WarmAction2752 (Plan)
open WarmForward2752 (ordinary)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

structure Pass where
  x : Mode
  plan : Plan
  degree : Nat := 0

abbrev Book := Slot → Mode → Pass

def common (s : Slot) (y : Mode) (p : Pass) :=
  decide ((s.j,s.far) ∈ WarmMenuFields2752.slots ∧ 12 ≤ p.x.pad ∧ p.x.pad ≤ 194 ∧ s.root ≤ 512)
    && WarmShare2752.same p.x y (fees s)

def checkFront (D : Nat) (s : Slot) (y : Mode) (p : Pass) :=
  let E := max D p.degree
  common s y p && decide (s.j < 8) && covered (front E) p.x E (fees s) p.plan s.root

def checkRear (D : Nat) (s : Slot) (y : Mode) (p : Pass) :=
  let E := max D p.degree
  common s y p && decide (8 ≤ s.j) &&
    [false,true].all fun a => [false,true].all fun b =>
      covered (rear E a b) p.x E (fees s) p.plan s.root

def fetchFront (D : Nat) (s : Slot) (p : Pass) :=
  let E := max D p.degree
  let w := value (front E) p.x E (fees s) p.plan s.root
  if E = D then WarmFlip2752.reversePlanes D w else WarmRepack2752.front D E w

def fetchRear (D : Nat) (s : Slot) (p : Pass) :=
  let E := max D p.degree
  WarmRepack2752.rear D E (WarmGather2752.collect E s p.x p.plan)

abbrev Check := Slot → Mode → Pass → Bool
abbrev Fetch := Slot → Pass → Nat

def valid (check : Check) (book : Book) : List Slot → Bool
  | [] => true
  | s::ss =>
    (s.root == 0 || (check s s.mode (book s s.mode) &&
      (!active ss || check s (ordinary s.mode) (book s (ordinary s.mode))))) &&
    valid check book ss

def read (fetch : Fetch) (book : Book) (s : Slot) (y : Mode) := fetch s (book s y)

def Sound (g : Layout) (D : Nat) (check : Check) (fetch : Fetch) : Prop :=
  ∀ s y p, check s y p = true → fetch s p = single g D s y

theorem front_sound (D : Nat) :
    Sound (WarmFront2752.box D) D (checkFront D) (fetchFront D) := by
  intro s y p ok
  simp only [checkFront,common,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b,c,d⟩,same⟩,lt⟩,h⟩ := ok
  have checked : WarmFlip2752.Checked (max D p.degree) s p.x p.plan := ⟨a,lt,b,c,d,h⟩
  simp only [fetchFront]
  split
  next e =>
    rw [e] at checked ⊢
    exact WarmFlip2752.shared checked same
  next => exact WarmRepack2752.front_eq (Nat.le_max_left _ _) checked same

theorem rear_sound (D : Nat) :
    Sound (WarmRear2752.box D) D (checkRear D) (fetchRear D) := by
  intro s y p ok
  simp only [checkRear,common,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b,c,d⟩,same⟩,lt⟩,h⟩ := ok
  refine WarmRepack2752.rear_eq (x := p.x) (plan := p.plan)
    (Nat.le_max_left D p.degree) ⟨a,lt,b,c,d,?_⟩ same
  intro u v
  exact List.all_eq_true.mp (List.all_eq_true.mp h u (by cases u <;> simp))
    v (by cases v <;> simp)

theorem banks {g : Layout} {D : Nat} {check : Check} {fetch : Fetch} {book : Book}
    {ss : List Slot} (sound : Sound g D check fetch) (ok : valid check book ss = true) :
    Banks g D (read fetch book) ss := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    refine ⟨?_,ih ok.2⟩
    intro hp
    obtain ⟨x,y⟩ := ok.1.resolve_left hp
    refine ⟨sound _ _ _ x,?_⟩
    intro ha
    exact sound _ _ _ (y.resolve_left (by simp [ha]))

end WarmBanks2752
