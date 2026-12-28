import WarmChoice2752

namespace WarmHorner2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmClip2752 WarmPush2752
open WarmPacked2752 WarmExtent2752 WarmRep2752 WarmChoice2752
open WarmAction2752 (horner weight)
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option Elab.async false

def stage (x : Mode) (h : Level) (u : Family) (r j : Nat) : Rows :=
  fun n => series x h u r n j

def inputs (g : Layout) (h : Level) (u : Family) (r d j t : Nat) :=
  (List.range' j t).map fun i => lookup g u (r-i*h.v) (d-i)

variable {g : Layout} {x : Mode} {D d r : Nat} {h : Level} {u : Family}
  {trim : Nat → Nat → Nat}

theorem stage_eq {j : Nat} (hj : j ≤ (r+h.v-1)/h.v) (n : Nat) :
    add (Inc x h (stage x h u r (j+1)) n)
      (scale (weight j) (atR u (r-j*h.v) n)) = stage x h u r j n := by
  funext s i
  cases n with
  | zero => simp [stage,series,hj,Inc,atR,add,zero]
  | succ n =>
    unfold stage atR
    rw [Inc, series, if_pos hj]
    exact Nat.add_comm _ _

theorem stage_fit (x : Mode) (h : Level) (u : Family) (r j : Nat)
    (ext : Within false u) (n : Nat) : Fits false n (stage x h u r j n) :=
  series_fit x (front := false) (h := h) (fun e => by cases e) ext r n j

theorem fold_eq (hg : Positive g) (hx : 12 ≤ x.pad) (law : MaskLaw g trim)
    (safe : ∀ n < D, Safe g h n) (ext : Within false u)
    (hd : d ≤ D) (small : ∀ j ≤ d, Small g (d-j) (stage x h u r j))
    (j t : Nat) (hj : j ≤ d) (len : j+t = min d ((r+h.v-1)/h.v)+1) :
    horner (machine g x trim) h d j (inputs g h u r d j t) =
      render g (sliced g (stage x h u r j)) (d-j) := by
  induction t generalizing j with
  | zero =>
    have over : ¬j ≤ (r+h.v-1)/h.v := by omega
    have e : stage x h u r j = fun _ => zero := by
      funext n
      cases n <;> simp [stage,series,over]
    rw [e]
    change 0 = render _ _ _
    symm
    apply WarmPlanes2752.zero_pack
    intro n _
    change WarmRect2752.rect g (localRow g n zero) = 0
    rw [WarmRect2752.rect_sheet hg, sheet_zero]
  | succ t ih =>
    have active : j ≤ (r+h.v-1)/h.v := by omega
    have p : Rep g (d-j)
        (packedPush g x h (d-j-1)
          (horner (machine g x trim) h d (j+1) (inputs g h u r d (j+1) t)))
        (Inc x h (stage x h u r (j+1))) := by
      by_cases last : j = d
      · have ht : t = 0 := by omega
        subst t
        rw [show d-j = 0 by omega]
        change Rep g 0 (packedPush g x h _ 0) _
        rw [packed_zero]
        refine change_rows (u := fun _ => zero) empty ?_
        intro n hn
        rw [show n = 0 by omega]
        rfl
      · have hj1 : j+1 ≤ d := by omega
        rw [ih (j+1) hj1 (by omega), show d-j-1 = d-(j+1) by omega,
          show d-j = d-(j+1)+1 by omega]
        exact lifted hg hx (fun n hn => safe n (by omega)) (small (j+1) hj1)
          (fun n _ => stage_fit x h u r (j+1) ext n)
    have q := WarmRep2752.times (weight j)
      (sliced_rep g (d-j) (atR u (r-j*h.v)))
    have rep := change_rows (v := stage x h u r j) (plus p q)
      (fun n _ => stage_eq active n)
    rw [inputs, List.range'_succ, List.map_cons, horner]
    exact finish law rep (small j hj)

end WarmHorner2752
