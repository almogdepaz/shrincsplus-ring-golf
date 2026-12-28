import WarmPass2752

namespace WarmCoverage2752
open WarmDemand2752 WarmMemo2752 WarmSweep2752 WarmAction2752 WarmPass2752
set_option maxHeartbeats 1800000
set_option Elab.async false

def erase : Memo → Memo
  | .empty => .empty
  | .entry d _ => .entry d 0
  | .branch a b => .branch (erase a) (erase b)

theorem low_eq (m : Memo) : low (erase m) = erase (low m) := by cases m <;> rfl
theorem high_eq (m : Memo) : high (erase m) = erase (high m) := by cases m <;> rfl

theorem store_eq (n k d w : Nat) (m : Memo) :
    erase (store d w n k m) = store d 0 n k (erase m) := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    by_cases h : k%2 = 0 <;> simp only [store,h,if_true,if_false,erase,low_eq,high_eq,ih]

theorem lookup_eq (n k : Nat) (m : Memo) :
    lookup n k (erase m) = (lookup n k m).map (fun a => (a.1,0)) := by
  induction n generalizing k m with
  | zero => cases m <;> rfl
  | succ n ih =>
    by_cases h : k%2 = 0 <;> simp [lookup,h,low_eq,high_eq,ih]

theorem request_eq (fs : List Level) (m : Memo) (r d : Nat) :
    request fs (erase m) r d = request fs m r d := by
  unfold request covers WarmMemo2752.find
  rw [lookup_eq]
  cases lookup 9 (r-1) m <;> rfl

theorem test_eq (h : Level) (ts : List Level) (a b : Memo) (r d : Nat) :
    test h ts (erase a) (erase b) r d = test h ts a b r d := by
  simp only [test,request_eq]

theorem accept_eq (h : Level) (ts : List Level) (a b : Memo) (r d D : Nat) :
    accept (h::ts) D (test h ts (erase a)) (erase b) r d =
    accept (h::ts) D (test h ts a) b r d := by
  simp only [accept,test_eq]

def skim (z : Memo × Bool) := (erase z.1,z.2)

theorem sweep_eq (h : Level) (ts : List Level) (a : Memo) (D code n : Nat) (f : Step) :
    skim (sweep (h::ts) D (test h ts a) f code n) =
    sweep (h::ts) D (test h ts (erase a)) (fun _ _ _ => 0) code n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sweep,← ih]
    simp only [skim,store_eq,accept_eq]

def scan (D : Nat) : List Level → Plan → Memo × Bool
  | [], [] => (.empty,true)
  | [], _::_ => (.empty,false)
  | _::_, [] => (.empty,false)
  | h::ts, (n,code)::more =>
    let z := scan D ts more
    let y := sweep (h::ts) D (test h ts z.1) (fun _ _ _ => 0) code n
    (y.1,z.2 && y.2)

theorem scan_eq (x : Kernel) (D p : Nat) (fs : List Level) (plan : Plan) :
    scan D fs plan = skim (run x D p fs plan) := by
  induction fs generalizing plan with
  | nil => cases plan <;> rfl
  | cons h ts ih =>
    cases plan with
    | nil => rfl
    | cons a more =>
      obtain ⟨n,code⟩ := a
      rw [scan,run,ih]
      simp only [skim,← sweep_eq h ts _ _ _ _ (step x p h ts (run x D p ts more).1)]

def sufficient (D : Nat) (fs : List Level) (plan : Plan) (r : Nat) :=
  let z := scan D fs plan
  z.2 && request fs z.1 r D

theorem covered_eq (g : WarmSheet2752.Layout) (x : WarmRaw2752.Mode)
    (D : Nat) (fs : List Level) (plan : Plan) (r : Nat) :
    covered g x D fs plan r = sufficient D fs plan r := by
  unfold covered sufficient bank
  rw [scan_eq (WarmChoice2752.machine g x (WarmMask2752.trim g)) D (WarmSheet2752.plane g)]
  simp only [skim,request_eq]

end WarmCoverage2752
