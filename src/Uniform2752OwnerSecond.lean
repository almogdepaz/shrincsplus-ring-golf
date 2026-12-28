import Uniform2752OwnerWire
import Uniform2752OwnerCoupling

/-!
No second-list charge on an unflawed owner tape (docs/reduction/FSOwnerSecond2752.md): the
combinatorial core, and its use for the two budget interfaces.

* `Blocked π res S o t`: the note's obstruction. At a tip with cap `n`, `n ≤ t`; at a join with cap
  `n`, `n ≤ t` or some half-step `k` has discovered at most `t` pairs while the child it reads
  (left at even `k`, right at odd `k`) is blocked at `k / 2`.
* `disc_length_mono`: the discovery list only grows.
* `blocked_cap`: on a good tree whose siblings have equal caps (`Shp.WF`), a blocked node has
  delivered its whole cap: `S.cap ≤ t`.
* `shape_wf`: the three owner shapes have equal sibling caps.
* `second_zero`: if a positive second pass gives a root blocked below its cap, then on a good tape
  the second pass is empty.
* `Coupling.ofSecond`: a `Coupling` from the 2,754 work bound on unflawed tapes and the obstruction.
* `Coupling.ofBilled`: the same for runs whose trace is `billed` (FSOwnerCoupling2752 section 5); only
  the obstruction and the failure comparison off flawed tapes remain.
* `hsec_of_blocked`: the premise of `OwnerWire.stateRun` from the obstruction off exception draws.

What the signer supplier still owes is the obstruction itself: a positive second witnesses a root
blocked at `j < cap` on its own tape (the note's local signer facts 1 to 4).
-/
set_option autoImplicit false

namespace Uniform2752.OwnerSecond
open ShrincsGolfCandidate.Match Shp

section core
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b))

/-- The obstruction of a node that has delivered `t` entries (offers at the root). -/
def Blocked : ∀ s : Shp, Orc N V s → ℕ → Prop
  | tip n, _, t => n ≤ t
  | join b n l r, o, t => n ≤ t ∨ ∃ k,
      (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2) k).length ≤ t ∧
      (if k % 2 = 0 then Blocked l o.1.1 (k / 2) else Blocked r o.2.1 (k / 2))

omit [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] in
theorem disc_length_mono {W : Type} (rel : W → W → Bool) (xs ys : List W) {a b : ℕ} (h : a ≤ b) :
    (disc rel xs ys a).length ≤ (disc rel xs ys b).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    simp only [disc, List.length_append]
    omega

theorem blocked_cap : ∀ {s : Shp} {o : Orc N V s} {t : ℕ},
    Goodn π res s o → s.WF → Blocked π res s o t → s.cap ≤ t
  | tip _, _, _, _, _, h => h
  | join b n l r, o, t, g, wf, h => by
    unfold Blocked at h
    rcases h with h | ⟨k, hk, hb⟩
    · exact h
    · unfold Goodn at g
      obtain ⟨⟨gl,gr⟩,_,_,gn⟩ := g
      unfold Shp.WF at wf
      obtain ⟨_,_,hc,wl,wr⟩ := wf
      have lx : (vls π res l o.1).length = l.cap := by
        rw [vls, List.length_map, Goodn.len π res gl]
      have ly : (vls π res r o.2).length = r.cap := by
        rw [vls, List.length_map, Goodn.len π res gr]
      have two : l.cap + r.cap ≤ k := by
        split at hb
        · have := blocked_cap gl wl hb
          omega
        · have := blocked_cap gr wr hb
          omega
      rw [lx, ly] at gn
      exact gn.trans ((disc_length_mono _ _ _ two).trans hk)
end core

/-- A Boolean form of `Shp.WF`. -/
def twin : Shp → Bool
  | tip _ => true
  | join _ n l r => decide (0 < n) && decide (0 < l.cap) && decide (l.cap = r.cap) && twin l && twin r

theorem twin_wf : ∀ s, twin s = true → s.WF
  | tip _, _ => trivial
  | join _ _ l r, h => by
    simp only [twin, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, twin_wf l h.1.2, twin_wf r h.2⟩

open Uniform2754.Calls (Width shape)

theorem shape_wf (w : Width) : (shape w).WF :=
  twin_wf _ (by cases w <;> decide +kernel)

section root
open Uniform2752.OwnerStage (OwnerRun)
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b))

/-- **An empty second pass on a good tape**, from the obstruction. -/
theorem second_zero {w : Width} (o : Orc N V (shape w)) (t : OwnerRun w)
    (g : Goodn π res (shape w) o)
    (obstruction : 0 < t.second → ∃ j, j < (shape w).cap ∧ Blocked π res (shape w) o j) :
    t.second = 0 := by
  by_contra h
  obtain ⟨j, hj, hb⟩ := obstruction (Nat.pos_of_ne_zero h)
  have := blocked_cap π res g (shape_wf w) hb
  omega
end root

section uses
open Finset BigOperators
open Alias29.Shortage (merkleNodeOf rsd)
open Uniform2754.Calls (Fresh flawed needed fails billed billed_work outcome)
open Uniform2754.Calls.Wire (Draw Table Place Bases packets exception tape)
open Uniform2752.StrictGate (SRequest)
open Uniform2752.OwnerStage (OwnerRun)
open Uniform2752.OwnerCoupling (Coupling)
open scoped Classical

/-- A `Coupling` whose good field comes from the 2,754 work bound and the obstruction. -/
def Coupling.ofSecond {r : SRequest} {w : Width} {Ω : Type} [Fintype Ω]
    (tape' : Ω → Fresh w) (uniform : ∀ g : Fresh w → ℝ, (𝔼 a, g (tape' a)) = 𝔼 p, g p)
    (run : Ω → OwnerRun w) (failed : Ω → Bool)
    (work : ∀ a, ¬ flawed merkleNodeOf rsd (tape' a) →
      (run a).v.work ≤ needed merkleNodeOf rsd r.good (tape' a).1)
    (obstruction : ∀ a, ¬ flawed merkleNodeOf rsd (tape' a) → 0 < (run a).second →
      ∃ j, j < (shape w).cap ∧ Blocked merkleNodeOf rsd (shape w) (tape' a).1.1 j)
    (fail_le : ∀ a, failed a = true → fails merkleNodeOf rsd r.good r.anyOffer (tape' a) = true) :
    Coupling r w Ω where
  tape := tape'
  uniform := uniform
  run := run
  failed := failed
  good a nf := by
    have z := second_zero merkleNodeOf rsd (tape' a).1.1 (run a)
      (by by_contra b; exact nf (.inl b)) (obstruction a nf)
    change (run a).v.work + (run a).second ≤ _
    rw [z, add_zero]
    exact work a nf
  fail_le := fail_le

/-- **The coupling of FSOwnerCoupling2752 section 5**: runs whose 2,754 trace is `billed`. The work
bound is `billed_work`, a flawed tape fails by definition, and what remains is the obstruction and
the failure comparison off the flawed tapes. -/
def Coupling.ofBilled {r : SRequest} {w : Width} {Ω : Type} [Fintype Ω]
    (tape' : Ω → Fresh w) (uniform : ∀ g : Fresh w → ℝ, (𝔼 a, g (tape' a)) = 𝔼 p, g p)
    (run : Ω → OwnerRun w) (failed : Ω → Bool)
    (hv : ∀ a, (run a).v = billed merkleNodeOf rsd r.good r.anyOffer (tape' a))
    (obstruction : ∀ a, ¬ flawed merkleNodeOf rsd (tape' a) → 0 < (run a).second →
      ∃ j, j < (shape w).cap ∧ Blocked merkleNodeOf rsd (shape w) (tape' a).1.1 j)
    (fail_good : ∀ a, ¬ flawed merkleNodeOf rsd (tape' a) → failed a = true →
      (outcome merkleNodeOf rsd r.good r.anyOffer (tape' a).1).2 = true) :
    Coupling r w Ω :=
  Coupling.ofSecond tape' uniform run failed
    (fun a nf => by rw [hv a]; exact billed_work merkleNodeOf rsd r.good r.anyOffer _ nf)
    obstruction
    (fun a f => by
      by_cases h : flawed merkleNodeOf rsd (tape' a)
      · simp [fails, h]
      · simp [fails, h, fail_good a h f])

/-- The premise of `OwnerWire.stateRun` from the obstruction off the exception draws. -/
theorem hsec_of_blocked {w : Width} {q : Place} {x : Table → Bases} (run : Table → OwnerRun w)
    (obstruction : ∀ h, ¬ exception w q (x (packets h)) h → 0 < (run (packets h)).second →
      ∃ j, j < (shape w).cap ∧
        Blocked merkleNodeOf rsd (shape w) (tape w q (x (packets h)) h).1 j) :
    ∀ h, ¬ exception w q (x (packets h)) h → (run (packets h)).second = 0 := fun h e =>
  second_zero merkleNodeOf rsd _ (run (packets h)) (by by_contra b; exact e (.inl b))
    (obstruction h e)
end uses

#print axioms disc_length_mono
#print axioms blocked_cap
#print axioms shape_wf
#print axioms second_zero
#print axioms Coupling.ofSecond
#print axioms Coupling.ofBilled
#print axioms hsec_of_blocked

end Uniform2752.OwnerSecond
