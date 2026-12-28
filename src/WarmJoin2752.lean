import WarmHorner2752

namespace WarmJoin2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmClip2752 WarmPush2752
open WarmPacked2752 WarmExtent2752 WarmRep2752 WarmChoice2752 WarmHorner2752
open WarmBound2752 WarmSweep2752 WarmAction2752 WarmPlanes2752
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option Elab.async false

variable {g : Layout} {x : Mode} {D d r b k l : Nat} {h : Level} {ts fs : List Level}
  {trim : Nat → Nat → Nat}

structure Setup (g : Layout) (x : Mode) (D b : Nat) (trim : Nat → Nat → Nat) : Prop where
  positive : Positive g
  size_pos : 0 < size g
  width : g.bits = (32+b)*D+4
  low : 12 ≤ x.pad
  high : x.pad ≤ 194
  mask : MaskLaw g trim

def actual (hg : Positive g) (hs : 0 < size g) (fit : Bounded g x fs D) :
    View fs D (plane g) where
  word := lookup g (raw x fs)
  stopped r d hr hd ht := by
    rw [lookup, render_slice _ _ _ hg]
    exact (view (materialize g x fs D hs fit)).stopped r d hr hd ht
  zero r d hr hd dead := by
    rw [lookup, render_slice _ _ _ hg]
    exact (view (materialize g x fs D hs fit)).zero r d hr hd dead
  project r d m hr hd hm := by
    rw [lookup, lookup, render_slice _ _ _ hg, render_slice _ _ _ hg]
    exact (view (materialize g x fs D hs fit)).project r d m hr hd hm

theorem raw_series (hp : 0 < r) (a : ¬WarmPath2752.single h r) (m : WarmPath2752.many h r) :
    stage x h (raw x ts) r 0 = atR (raw x (h::ts)) r := by
  funext n
  have hr : r ≠ 0 := by omega
  cases n <;> simp only [stage,atR,raw,level,pick,if_neg hr,if_neg a,if_pos m]

theorem recurs (setup : Setup g x D b trim) (safe : AllSafe g D (h::ts))
    (tail : Budgets (2^b) ts l) (inc : l ≤ k) (hk : k < 16384)
    (gap : l*2^b+k*WarmTotal2752.cost h ≤ k*2^b)
    (fit : Bounded g x (h::ts) D) (below : Bounded g x ts D) :
    Recurrence (machine g x trim) (actual setup.positive setup.size_pos fit)
      (actual setup.positive setup.size_pos below) := by
  intro r d hp hr hd hl ht
  change action _ _ _ (lookup g (raw x (h::ts))) (lookup g (raw x ts)) r d =
    lookup g (raw x (h::ts)) r d
  unfold action
  by_cases a : WarmPath2752.single h r
  · rw [if_pos a]
    exact choice setup.positive setup.low setup.mask safe fit hp hr hd hl a
  rw [if_neg a]
  have m : WarmPath2752.many h r := by
    by_cases m : WarmPath2752.many h r
    · exact m
    unfold WarmPath2752.single at a
    unfold WarmPath2752.many at m
    exact False.elim (ht (by simp [terminal,show r ≠ 0 by omega,a,m]))
  have small : ∀ j ≤ d, Small g (d-j) (stage x h (raw x ts) r j) := by
    intro j hj n hn s i
    rw [setup.width]
    exact digit hk (by omega : n+j ≤ D)
      (repeated setup.high (raw_bound setup.high tail).2 inc gap r n j) s i
  have eq := fold_eq setup.positive setup.low setup.mask (fun n hn => safe h (by simp) n hn)
    (raw_ext x ts) hd small 0 (1+min d ((r+h.v-1)/h.v)) (by omega) (by omega)
  rw [raw_series hp a m, Nat.sub_zero] at eq
  rw [WarmAction2752.times, List.range_eq_range']
  exact eq

theorem valid (setup : Setup g x D b trim) (safe : AllSafe g D fs)
    (hb : Budgets (2^b) fs k) (hk : k < 16384) :
    Admits (machine g x trim) (actual setup.positive setup.size_pos
      (bounded setup.high hb hk setup.width)) := by
  induction hb with
  | nil => exact .nil _
  | @cons h ts k l tail inc gap mass ih =>
    have hs : AllSafe g D ts := fun f hf => safe f (List.mem_cons_of_mem _ hf)
    have hl : l < 16384 := by omega
    exact .cons _ _ (recurs setup safe tail inc hk gap _ (bounded setup.high tail hl setup.width))
      (ih hs hl)

theorem root (setup : Setup g x D b trim) (safe : AllSafe g D fs)
    (hb : Budgets (2^b) fs k) (hk : k < 16384) (plan : Plan)
    (ok : (run (machine g x trim) D (plane g) fs plan).2 = true) (hr : r ≤ 512)
    (hc : request fs (run (machine g x trim) D (plane g) fs plan).1 r D = true) :
    readWord (plane g) fs (run (machine g x trim) D (plane g) fs plan).1 r D =
      WarmQuadrant2752.word g x fs r D := by
  rw [root_eq _ _ (valid setup safe hb hk) plan ok r hr hc]
  change lookup g (raw x fs) r D = _
  rw [lookup, render_slice _ _ _ setup.positive]
  rfl

end WarmJoin2752
