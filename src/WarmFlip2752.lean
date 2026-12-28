import WarmPass2752
import WarmFront2752

namespace WarmFlip2752
open WarmRaw2752 WarmChain2752 WarmFront2752 WarmPacked2752 WarmSheet2752
open WarmPass2752 WarmClip2752 WarmAxis2752 WarmForward2752 WarmChoice2752
open WarmAction2752 (Plan)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def reversePlanes (D w : Nat) :=
  let p := plane (box D)
  encode p (fun n => (w >>> (p*(D-n))) % 2^p) (D+1)

def Checked (D : Nat) (s : Slot) (x : Mode) (plan : Plan) : Prop :=
  (s.j,s.far) ∈ WarmMenuFields2752.slots ∧ s.j < 8 ∧ 12 ≤ x.pad ∧ x.pad ≤ 194 ∧
    s.root ≤ 512 ∧ covered (box D) x D (fees s) plan s.root = true

variable {s : Slot} {x : Mode} {D : Nat} {plan : Plan}

theorem encode_congr {a b : Nat → Nat} (p k : Nat) (eq : ∀ i < k, a i = b i) :
    encode p a k = encode p b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [encode,encode,eq k (Nat.lt_succ_self _),ih (fun i hi => eq i (by omega))]

theorem sheet_eq (D n : Nat) (u : Rows) : sheet (box D) n (u n) = coeff (box D) u n := by
  have pos : Positive (box D) := by simp [Positive,box]
  rw [← WarmRect2752.rect_sheet pos,coeff,WarmRect2752.rect,WarmRect2752.rect]
  apply encode_congr
  intro s hs
  apply encode_congr
  intro i hi
  exact if_pos ⟨hs,hi⟩

theorem reverse_eq (ok : Checked D s x plan) :
    reversePlanes D (value (box D) x D (fees s) plan s.root) = single (box D) D s x := by
  obtain ⟨hs,hj,lo,hi,hr,ok⟩ := ok
  obtain ⟨hb,hk⟩ := WarmSlot2752.certified hs s.policy
  have eq : WarmMenuFields2752.radix s.j = 2^19 := if_pos hj
  rw [eq] at hb
  have setup : WarmJoin2752.Setup (box D) x D 19 (WarmMask2752.trim (box D)) :=
    ⟨by simp [Positive,box],by simp [size,box],rfl,lo,hi,WarmMask2752.law _⟩
  have safe : AllSafe (box D) D (fees s) := early_safe hs hj
  have fit := WarmBound2752.bounded hi hb hk setup.width
  simp only [covered,bank,Bool.and_eq_true] at ok
  unfold value bank
  rw [WarmJoin2752.root setup safe hb hk plan ok.1 hr ok.2]
  apply encode_congr
  intro n hn
  have h : n ≤ D := by omega
  have r := WarmPlanes2752.read_plane (plane (box D))
    (fun i => sheet (box D) i (raw x (fees s) i s.root)) D n h
    (fun i hu => sheet_fits _ _ _ (fit _ _ hr hu))
  exact r.trans (sheet_eq D n (atR (raw x (fees s)) s.root))

theorem shared {y : Mode} (ok : Checked D s x plan)
    (same : WarmShare2752.same x y (fees s) = true) :
    reversePlanes D (value (box D) x D (fees s) plan s.root) = single (box D) D s y := by
  rw [reverse_eq ok]
  have e : raw x (fees s) = raw y (fees s) := by
    funext n r
    exact WarmShare2752.share same r n
  unfold single
  rw [e]

end WarmFlip2752
