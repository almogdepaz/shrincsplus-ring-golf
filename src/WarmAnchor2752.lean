import WarmChain2752

namespace WarmAnchor2752
open WarmDemand2752 WarmPacked2752 WarmRaw2752 WarmSheet2752 WarmFeed2752
open WarmForward2752 WarmRead2752 WarmFeedBudget2752 WarmBound2752
open WarmRep2752 (Inc Small)
open WarmCompose2752 (SupportedRows)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def anchor : Level := ⟨0,1024,2,0,0,0⟩
def fixed : Mode := ⟨12,false⟩

def joint (a b : Rows) := plus a (times P (Inc fixed anchor b))

def joinWord (g : Layout) (D a b : Nat) :=
  (a+P*(radix g*WarmPush2752.mix g anchor fixed.pad*b)) % radix g^(D+1)

variable {B k l t D : Nat} {a b : Rows} {g : Layout}

theorem joint_bound (ha : Bound B l a) (hb : Bound B k b) (hl : l ≤ t)
    (gap : l*B+k*1026 ≤ t*B) : Bound B t (joint a b) := by
  intro n N
  cases n with
  | zero =>
    simp only [joint,plus,times,Inc,WarmTotal2752.total_add,WarmTotal2752.total_scale,
      WarmTotal2752.total_zero,Nat.mul_zero,Nat.add_zero]
    exact raise ha hl 0 N
  | succ n =>
    simp only [joint,plus,times,Inc,WarmTotal2752.total_add,WarmTotal2752.total_scale]
    have h := WarmMenuGrowth2752.anchor gap (ha (n+1) N) (hb n N)
    have p := WarmTotal2752.total_push fixed anchor n N (b n) (by decide)
    change WarmTotal2752.total N (push fixed anchor n (b n)) ≤ 1026*WarmTotal2752.total N (b n) at p
    rw [Nat.mul_left_comm 1026 P] at h
    exact WarmMenuGrowth2752.shrink h (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ p))

theorem joint_eq (wide : Wide g D anchor) (hs : SupportedRows D b)
    (fit : Small g D (joint a b)) :
    joinWord g D (eval g a D) (eval g b D) = eval g (joint a b) D := by
  have step : WarmResidue2752.Same (radix g^(D+1))
      (eval g (Inc fixed anchor b) D) (radix g*WarmPush2752.mix g anchor fixed.pad*eval g b D) := by
    cases D with
    | zero =>
      rw [constant,Nat.pow_one]
      refine ⟨WarmPush2752.mix g anchor fixed.pad*eval g b 0,0,?_⟩
      rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc]
    | succ D =>
      have eq := ordinary_step fixed wide (Nat.lt_succ_self D)
        (u := b) (fun n h => hs n (by omega))
      change eval g (Inc fixed anchor b) (D+1) = _ at eq
      rw [eq,next g b D,Nat.mul_add]
      refine ⟨WarmPush2752.mix g anchor fixed.pad*coeff g b (D+1),0,?_⟩
      rw [Nat.mul_zero,Nat.add_zero,Nat.pow_succ (radix g) (D+1)]
      ac_rfl
  have z := WarmResidue2752.congruent
    (WarmResidue2752.add (WarmResidue2752.refl _ (eval g a D)) (WarmResidue2752.mul P step))
  have small := (eval_fit fit).1
  unfold joint at small ⊢
  rw [plus_eval,times_eval] at small ⊢
  rw [joinWord,← z,Nat.mod_eq_of_lt small]

end WarmAnchor2752
