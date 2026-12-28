import WarmPolicyData2752
import WarmPath2752

namespace WarmPolicy2752
open WarmPolicyData2752 WarmDemand2752
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

def policy (q s v : Nat) :=
  let j := Nat.log2 (v + if s ≥ 10 then 4 else 2)
  let i := (planes.getD ((q-3)*12+s) 0 >>> (10*j)) % 1024
  data.getD i 0

def alternate : Nat → Nat
  | 0 => 0
  | n+1 => 1+4*alternate n

def valid (w : Nat) :=
  (w >>> 1024 == 0) && ((w &&& (w >>> 1) &&& alternate 512) == 0)

theorem checked : data.all valid = true := by decide +kernel

theorem valid_at (i : Nat) : valid (data.getD i 0) = true := by
  unfold Array.getD
  split
  next hi => exact Array.all_eq_true.mp checked i hi
  next => decide +kernel

theorem policy_valid (q s v : Nat) : valid (policy q s v) = true :=
  valid_at _

theorem alternate_bit (n i : Nat) (hi : i < n) : (alternate n).testBit (2*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [alternate,Nat.mul_zero,Nat.testBit_zero,decide_eq_true_eq]
      omega
    | succ i =>
      rw [show 2*(i+1) = 2+2*i by omega, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow,
        alternate,show (1+4*alternate n)/2^2 = alternate n by omega]
      exact ih i (by omega)

theorem disjoint {w i : Nat} (h : valid w = true) (hi : i < 512) :
    (w.testBit (2*i) && (w >>> 1).testBit (2*i)) = false := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  have e := congrArg (fun a : Nat => a.testBit (2*i)) h.2
  simpa only [Nat.testBit_and, alternate_bit _ _ hi, Bool.and_true, Nat.zero_testBit] using e

def code (w r : Nat) := (w >>> index r)%4

theorem decode_pair (w r : Nat) :
    (w.testBit (index r) = true ↔ code w r % 2 = 1) ∧
    ((w >>> 1).testBit (index r) = true ↔ code w r / 2 = 1) := by
  have a := Nat.testBit_shiftRight (i := index r) (j := 0) w
  have b := Nat.testBit_shiftRight (i := index r) (j := 1) w
  rw [Nat.add_zero,Nat.testBit_zero] at a
  rw [← Nat.testBit_shiftRight (i := 1) (j := 0) (w >>> index r),Nat.testBit_zero,
    Nat.shiftRight_eq_div_pow,show (2:Nat)^1 = 2 by decide] at b
  rw [Nat.testBit_shiftRight,Nat.add_comm 1,← a,← b,decide_eq_true_eq,decide_eq_true_eq]
  unfold code
  omega

theorem action (q s v r : Nat) (hr : r ≤ 512) :
    let w := policy q s v
    code w r < 3 ∧ (w.testBit (index r) = true ↔ code w r = 1) ∧
      ((w >>> 1).testBit (index r) = true ↔ code w r = 2) := by
  let w := policy q s v
  have h := disjoint (policy_valid q s v) (show r-1 < 512 by omega)
  change (w.testBit (index r) && (w >>> 1).testBit (index r)) = false at h
  have ne : ¬ (code w r % 2 = 1 ∧ code w r / 2 = 1) := by
    rintro ⟨a,b⟩
    rw [(decode_pair w r).1.mpr a,(decode_pair w r).2.mpr b] at h
    contradiction
  have lt : code w r < 4 := Nat.mod_lt _ (by decide)
  change code w r < 3 ∧ (w.testBit (index r) = true ↔ code w r = 1) ∧ ((w >>> 1).testBit (index r) = true ↔ code w r = 2)
  rw [(decode_pair w r).1,(decode_pair w r).2]
  refine ⟨by omega, ?_, ?_⟩ <;> constructor <;> intro <;> omega

end WarmPolicy2752
