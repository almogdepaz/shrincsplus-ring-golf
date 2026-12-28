import WarmForward2752
import WarmResidue2752

namespace WarmCompose2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmExtent2752 WarmSheet2752
open WarmAxis2752 WarmRect2752 WarmPush2752 WarmFeed2752 WarmFusion2752 WarmForward2752
open WarmRep2752 (Inc)
open WarmResidue2752 (Same)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def SupportedRows (d : Nat) (u : Rows) := ∀ n ≤ d, Fits false n (u n)

def Formula (g : Layout) (z t : Nat) : Rel := fun d a b c =>
  SupportedRows d a ∧ SupportedRows d b ∧ SupportedRows d c ∧
  eval g a 0 = z*eval g b 0 ∧
  Same (radix g^(d+1)) (eval g a d) (z*eval g b d+t*eval g c d)

variable {g : Layout} {D n d z t : Nat} {a b c : Rows} {f : Level} {fs : List Level}

theorem raised (x : Mode) (f : Level) (h : SupportedRows d a) :
    SupportedRows (d+1) (Inc x f a) := by
  intro n hn
  cases n with
  | zero => exact WarmExtent2752.blank
  | succ n => exact step x (f := f) (fun e => by cases e) (h n (by omega))

theorem raised0 (x : Mode) (f : Level) (a : Rows) : SupportedRows 0 (Inc x f a) := by
  intro n hn
  rw [show n = 0 by omega]
  exact WarmExtent2752.blank

theorem laws (x : Mode) (z t : Nat) (wide : ∀ f ∈ fs, Wide g D f) :
    Laws (Formula g z t) x x (ordinary x) D fs where
  zero d _ := by
    have blank : SupportedRows d zeros := fun _ _ => WarmExtent2752.blank
    refine ⟨blank,blank,blank,?_,?_⟩
    · simp [zero_eval]
    · simp only [zero_eval,Nat.mul_zero,Nat.add_zero]
      exact WarmResidue2752.refl _ _
  add := by
    intro d a b c u v w ha hb
    obtain ⟨aa,ab,ac,ae,ap⟩ := ha
    obtain ⟨ba,bb,bc,be,bp⟩ := hb
    refine ⟨fun n h => sum (aa n h) (ba n h), fun n h => sum (ab n h) (bb n h),
      fun n h => sum (ac n h) (bc n h),?_,?_⟩
    · rw [plus_eval,plus_eval,ae,be,Nat.mul_add]
    · rw [plus_eval,plus_eval,plus_eval,Nat.mul_add z,Nat.mul_add t,Nat.add_add_add_comm]
      exact WarmResidue2752.add ap bp
  scale := by
    intro k d a b c ha
    obtain ⟨aa,ab,ac,ae,ap⟩ := ha
    refine ⟨fun n h => scalar k (aa n h),fun n h => scalar k (ab n h),
      fun n h => scalar k (ac n h),?_,?_⟩
    · rw [times_eval,times_eval,ae,Nat.mul_left_comm k z]
    · rw [times_eval,times_eval,times_eval,Nat.mul_left_comm z k,Nat.mul_left_comm t k,
        ← Nat.mul_add]
      exact WarmResidue2752.mul k ap
  base f _ a b c := by
    refine ⟨raised0 _ _ _,raised0 _ _ _,raised0 _ _ _,?_,?_⟩
    · simp [constant]
    · simp only [constant,Nat.mul_zero,Nat.add_zero]
      exact WarmResidue2752.refl _ _
  step := by
    intro f hf d a b c hd h
    obtain ⟨aa,ab,ac,ae,ap⟩ := h
    refine ⟨raised _ _ aa,raised _ _ ab,raised _ _ ac,?_,?_⟩
    · simp [constant]
    · rw [Nat.pow_succ (radix g) (d+1),ordinary_step x (wide _ hf) hd ac]
      exact WarmResidue2752.pushed ae ap (push_step x (wide _ hf) hd aa)
        (push_step x (wide _ hf) hd ab)

theorem unit_eval (g : Layout) (hg : 0 < size g) (d : Nat) : eval g unit d = 1 := by
  induction d with
  | zero =>
    rw [initial, coeff, rect_eq]
    have pos : 0 < g.cols := by
      by_cases e : g.cols = 0
      · simp [size,e] at hg
      omega
    have eq : WarmClip2752.flat g (turn g 0 (unit 0)) = fun i => if i = 0 then 1 else 0 := by
      funext i
      by_cases h : i = 0
      · simp [WarmClip2752.flat,turn,orient,unit,WarmQuadrant2752.axis,h]
      have p : i/g.cols ≠ 0 ∨ i%g.cols ≠ 0 := by
        have a := Nat.mod_add_div i g.cols
        by_cases b : i/g.cols = 0
        · rw [b,Nat.mul_zero] at a
          omega
        exact Or.inl b
      rcases p with e|e <;> simp [WarmClip2752.flat,turn,orient,h,e]
    rw [eq,first _ _ hg]
  | succ d ih =>
    rw [next,ih,coeff,unit_zero _ (by omega),coeff_blank,Nat.zero_mul,Nat.add_zero]

theorem reduce_to (g : Layout) (a : Rows) (hd : d ≤ D) :
    Same (radix g^(d+1)) (eval g a d) (eval g a D) := by
  induction D with
  | zero => rw [show d = 0 by omega]; exact WarmResidue2752.refl _ _
  | succ D ih =>
    by_cases h : d = D+1
    · rw [h]; exact WarmResidue2752.refl _ _
    apply WarmResidue2752.trans (ih (by omega))
    rw [next g a D, show D+1 = d+1+(D-d) by omega, Nat.pow_add (radix g) (d+1) (D-d)]
    refine ⟨radix g^(D-d)*coeff g a (d+1+(D-d)),0,?_⟩
    rw [Nat.mul_zero,Nat.add_zero]
    ac_rfl

theorem compose (x : Mode) (s : Rows) (r : Nat) (hg : 0 < size g)
    (wide : ∀ f ∈ fs, Wide g D f) (hs : SupportedRows D s) :
    let z := eval g s 0
    let t := eval g s D - z
    eval g (out x s fs r) D % (radix g^(D+1)) =
      (z*eval g (WarmChoice2752.atR (raw x fs) r) D +
       t*eval g (WarmChoice2752.atR (raw (ordinary x) fs) r) D) % (radix g^(D+1)) := by
  let z := eval g s 0
  let t := eval g s D - z
  have start : ∀ d ≤ D, Formula g z t d s unit unit := by
    intro d hd
    have su : SupportedRows d unit := fun _ _ => singleton
    refine ⟨fun n hn => hs n (by omega),su,su,?_,?_⟩
    · rw [unit_eval g hg,Nat.mul_one]
    · have le : z ≤ eval g s D := by
        unfold z
        clear hs wide hd
        induction D with
        | zero => exact Nat.le_refl _
        | succ D ih => rw [next]; omega
      rw [unit_eval g hg,Nat.mul_one,Nat.mul_one,show z+t = eval g s D from Nat.add_sub_of_le le]
      exact reduce_to g s hd
  have a := fusion (laws x z t wide) start D (Nat.le_refl _) r
  rw [feed_unit,feed_unit] at a
  exact WarmResidue2752.congruent a.2.2.2.2

end WarmCompose2752
