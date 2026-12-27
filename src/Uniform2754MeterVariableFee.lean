import Uniform2754TransportBottomDriverOuterMeterPosted

/-! Statement and proofs.

New module: the variable-fee generalization of `Meter.posted_pay`, from
docs/reduction/Uniform2754WorkerThreeReaderFees.md. A `Charge` fixes, before the tape is drawn,
the coordinate vector `x`, an input fee `g s` and an output test `test s z` on every pre-step
snapshot `s` and current tape word `z`, subject to (1) of the note:
`0 ≤ g s ≤ floorQ (= 2^-128)` and `g s + h s ≤ Menu.c`, `h s = singleDraw.ev (flag (test s ·))`,
and zero fee and the false test at every snapshot that is not an unframed ask (`Unframed`:
`some ((.ask q _, _), _)` with `frame q = none`; signs, framed asks, `done` and `none` are free).
The reward charges `∑ j, g` plus the indicator of `∃ j, test (s j) (d j)`.
`posted_pay`: the same posted estimate as `Meter.posted_pay`, by the endpoint identity
`local_add` (two endpoints, `g ≤ f` and `g + h ≤ c ≤ X`) and the same path induction.
`player_eq`: the player is `Meter.player` for any gauge with the same coordinate vector,
so the right side is the original one. The zero charge (`g = 0`, `test = False`) satisfies
every hypothesis. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.Meter.Var
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live




/-! ### The charge -/

/-- An unframed ask: the only snapshots that may carry a fee or a test. -/
def Unframed : Snapshot sz K → Prop
  | some ((.ask q _, _), _) => frame q = none
  | _ => False

/-- Input fee `g` and output test `test`, with (1) of ReaderFees §1. -/
structure Charge (sz : Sizes) (K : Type) where
  x : K × Coord → Label
  g : Snapshot sz K → ℚ
  test : Snapshot sz K → Answer → Prop
  nn : ∀ s, 0 ≤ g s
  le_f : ∀ s, g s ≤ floorQ
  le_c : ∀ s, g s + singleDraw.ev (fun z => flag (test s z)) ≤ Menu.c
  free : ∀ s, ¬ Unframed s → g s = 0 ∧ ∀ z, ¬ test s z

variable (F : Charge sz K)
variable (pg : Raw sz Bool) (d : Tape n)
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)
variable (V : Tape n → Channel sz (K × Coord))
variable (U : Tape (n+1) → Channel sz (K × Coord))

def fee (s : Snapshot sz K) := ENNReal.ofReal (F.g s : ℝ)

theorem free_fee {s : Snapshot sz K} (h : ¬ Unframed s) : fee F s = 0 := by
  simp [fee, (F.free s h).1]

theorem not_none : ¬ Unframed (none : Snapshot sz K) := fun h => h

def finalPay (y : State) (l : States sz K) :=
  (∑ i : Fin n, fee F l[i.val]?) +
  (if (past ∨ ∃ i, F.test l[i.val]? (d i)) ∨ seenMain game.covered C y then 1 else 0)

theorem final_front (z : Answer) (t : Raw sz Bool) (y : State) (l : States sz K) :
    front t es rel (finalPay F (put z d) game C past) y l =
      fee F (some ((t,es),rel)) + finalPay F d game C
        (past ∨ F.test (some ((t,es),rel)) z) y l := by
  unfold front finalPay
  rw [Fin.sum_univ_succ]
  simp only [put,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Fin.cons_zero,Fin.cons_succ,add_assoc]
  congr 1
  congr 1
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 = @ite ℝ≥0∞ q b 1 0 := by
    have he := propext h
    subst q
    rw [Subsingleton.elim a b]
  apply aux
  simp only [Fin.exists_fin_succ,put,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    List.getElem?_cons_zero,List.getElem?_cons_succ,or_assoc]

def pathAvg :=
  avg (fair n) (fun t => path (config game) (V t) F.x frame pg es rel n L init
    (finalPay F t game C past))
def winNext (z : Answer) := past ∨ F.test (some ((pg,es),rel)) z

theorem expose {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) F.x frame pg es rel (n+1) L init
        (finalPay F (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) F.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay F (put z d) game C past)))) :
    pathAvg F pg game C L es rel init past U =
    fee F (some ((pg,es),rel)) + avg singleDraw (fun z => expectedValue dist fun y =>
      pathAvg F (next z y).1.1 game C l (next z y).1.2 (next z y).2 (future y)
        (winNext F pg es rel past z) (tailChannel U z)) := by
  unfold pathAvg
  rw [avg_put,←avg_const singleDraw (fee F (some ((pg,es),rel))),←avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPay F (put z d) game C past) =
      fun y l => fee F (some ((pg,es),rel)) +
        finalPay F d game C (winNext F pg es rel past z) y l := by
    funext y l'
    exact final_front F d game C es rel past z pg y l'
  simp only [branch z,eq]
  simp only [path,EV,expectedValue_add,ev_const,avg_add,avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) F.x frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPay F t game C (winNext F pg es rel past z)))

/-! ### The one-step inequality -/

section Step
variable {x : ℚ} (lo : floorQ ≤ x) (hi : x ≤ 1)
include lo hi in
/-- The two-endpoint inequality (4): `g + a_n + t_n h ≤ a_{n+1}` from `g ≤ f`, `g + h ≤ c ≤ x`. -/
theorem local_add {gq hq : ℚ} (hg0 : 0 ≤ gq) (hh0 : 0 ≤ hq) (hgf : gq ≤ floorQ)
    (hgh : gq + hq ≤ x) (n : ℕ) :
    ENNReal.ofReal (gq:ℝ) + allowance x n + unused x n * ENNReal.ofReal (hq:ℝ) ≤
      allowance x (n+1) := by
  have a := decay x lo hi
  have hn : 0 ≤ (1-(x-floorQ))^n := pow_nonneg a.1 _
  unfold Stopped.allowance unused tailWeight
  rw [←ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hn),
    ←ENNReal.ofReal_add (Rat.cast_nonneg.mpr hg0) (Rat.cast_nonneg.mpr (bounds lo hi n).1),
    ←ENNReal.ofReal_add (add_nonneg (Rat.cast_nonneg.mpr hg0) (Rat.cast_nonneg.mpr (bounds lo hi n).1))
      (mul_nonneg (Rat.cast_nonneg.mpr hn) (Rat.cast_nonneg.mpr hh0)),
    ← Rat.cast_mul,←Rat.cast_add,←Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have ht : (1-(x-floorQ))^n ≤ 1 := pow_le_one₀ a.1 a.2
  unfold Stopped.cost
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination (1-(1-(x-floorQ))^n) * hgf + (1-(x-floorQ))^n * hgh
end Step

local notation "X" => price game C
local notation "seen" => seenMain game.covered C

theorem rate_nonneg (s : Snapshot sz K) : 0 ≤ singleDraw.ev (fun z => flag (F.test s z)) :=
  sum_nonneg fun z _ => mul_nonneg (singleDraw.pos z) (by dsimp only; unfold flag; split <;> norm_num)

theorem fresh_move :
    fee F (some ((pg,es),rel)) + avg singleDraw (fun z =>
      reserve X n (winNext F pg es rel past z ∨ seen init)) ≤ reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  let st := ((pg,es),rel)
  have hfee : fee F (some st) ≤ ENNReal.ofReal (floorQ:ℝ) :=
    ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (F.le_f _))
  have small : Menu.c ≤ X := le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),← full_add]
    refine add_le_add hfee ?_
    rw [← avg_const singleDraw (fullCost X n)]
    exact avg_mono _ (fun _ => reserve_le lo hi _ _)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  let f := fun z => ENNReal.ofReal (flag (F.test (some st) z) : ℝ)
  have cap (z) : reserve X n (winNext F pg es rel past z ∨ seen init) ≤
      Stopped.allowance X n + unused X n * f z := by
    rw [reserve]
    split
    · rename_i hit
      have hm : F.test (some st) z := by unfold winNext at hit; unfold st; tauto
      simp only [full_eq lo hi,f,flag,if_pos hm,Rat.cast_one,ENNReal.ofReal_one,mul_one,le_refl]
    exact le_self_add
  refine (add_le_add le_rfl (avg_mono singleDraw cap)).trans ?_
  rw [avg_add,avg_const]
  have eq : avg singleDraw (fun z => unused X n * f z) = unused X n * avg singleDraw f := by
    simp only [avg,mul_sum,mul_assoc]
  rw [eq,←add_assoc]
  have hf : avg singleDraw f = ENNReal.ofReal (singleDraw.ev (fun z => flag (F.test (some st) z)):ℝ) :=
    avg_nonneg _ _ (by intro i; unfold flag; split <;> norm_num)
  rw [hf]
  exact local_add lo hi (F.nn _) (rate_nonneg F _) (F.le_f _) ((F.le_c _).trans small) n

/-! ### Path induction -/

def Bounded (n : ℕ) :=
  ∀ (pg : Raw sz Bool) (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State)
    (past : Prop) (V : Tape n → Channel sz (K × Coord)), Timed V es.length →
    pathAvg F pg game C L es rel init past V ≤ reserve X n (past ∨ seen init)
local notation "IH" => Bounded F game C n (sz:=sz)

theorem by_digest (ih : IH) (ok : Timed U es.length) (out : ¬ Unframed (some ((pg,es),rel)))
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (more : ∀ z y, ∃ e, (next z y).1.2 = e :: es)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ))
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) F.x frame pg es rel (n+1) L init
        (finalPay F (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) F.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay F (put z d) game C past)))) :
    pathAvg F pg game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  rw [expose F pg game C L es rel init past U dist next future l branch,
    free_fee F out,zero_add,←avg_const singleDraw (reserve X (n+1) (past ∨ seen init))]
  apply avg_mono
  intro z
  have eq : winNext F pg es rel past z = past :=
    propext (or_iff_left ((F.free _ out).2 z))
  rw [eq]
  refine le_trans ?_ (digest_move game C init past dist future price_ok)
  apply expectedValue_mono
  intro y
  apply ih
  obtain ⟨v,hv⟩ := more z y
  rw [hv]
  exact tail_timed es U ok z v

def digestNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (p : Option _root_.Alias29.Digest.Answer × State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible F.x rel
  let r := (cached q es).getD ((pick U z).fiber es q v p.1)
  ((k r,.read q r :: es),rel)

theorem hash_bound (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) {x m} (e : frame q = some (x,m)) :
    pathAvg F (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest F _ game C L es rel init past U ih ok (by simp [Unframed, e])
    (hqStep (config game) x m init) (digestNext F es rel U q k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := hqStep_phi_le game.covered C (config game) x m init
    rw [unseen game.covered C _ clear,zero_add] at h
    exact h.trans (rates game C).2.2
  intro z t
  rw [path_hash (e:=e)]
  have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
    (by simp [put])).2.2.1
  simp only [h,digestNext,pick]

def issueNext (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (z : Answer) (p : Option (Salt × _root_.Alias29.Digest.Answer) × State) : RunState sz (K × Coord) :=
  let y := fun i => rel i || (pick U z).grant es m i
  let v := PublicRun.visible F.x y
  let r := (pick U z).payload es m v p.1
  ((k r,.issue m r :: es),y)

theorem issue_bound (ih : IH) (ok : Timed U es.length)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    pathAvg F (.sign m k) game C (L+1) es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest F _ game C _ es rel init past U ih ok (fun h => h)
    (signStep (config game) m init) (issueNext F es rel U m k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := signStep_phi_le game.covered C (config game) m init
    rw [unseen game.covered C _ clear] at h
    exact h.trans bot_le
  intro z t
  rw [path_sign]
  have h := ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0)) (by simp [put])
  simp only [h.1,h.2.1,issueNext,pick]

def otherNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (_ : State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible F.x rel
  let r := (cached q es).getD ((pick U z).other es q v)
  ((k r,.read q r :: es),rel)

theorem other_bound (quiet : game.oth = pure false) (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) (e : frame q = none) :
    pathAvg F (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine le_trans (le_of_eq (expose F _ game C L es rel init past U (otherStep (config game) init)
    (otherNext F es rel U q k) id L ?_)) ?_
  · intro z t
    rw [path_other (e:=e)]
    have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
      (by simp [put])).2.2.2
    simp only [h,otherNext,pick,id]
  · rw [Stopped.silent game quiet]
    refine le_trans ?_ (fresh_move F (.ask q k) game C es rel init past)
    apply add_le_add le_rfl
    apply avg_mono
    intro z
    rw [expectedValue_pure]
    exact ih _ _ _ _ _ _ _ (tail_timed es U ok z _)

theorem stopped_pay (endrun : ∀ t, run (config game) ((V t).proj F.x
    frame pg es rel).player n L init = pure init)
    (empty : ∀ t, (V t).prefixOf F.x frame
      (fun z => digestAt init.core z.1 z.2) (signedAt init.core) n pg es rel L = []) :
    pathAvg F pg game C L es rel init past V ≤ reserve X n (past ∨ seen init) := by
  unfold pathAvg
  rw [←avg_const (fair n) (reserve X n _)]
  apply avg_mono
  intro t
  unfold path EV
  rw [endrun,expectedValue_pure,empty]
  have h : 0 ≤ floorQ * n := mul_nonneg floor_nonneg (Nat.cast_nonneg _)
  have n0 := F.free none not_none
  simp only [finalPay,List.getElem?_nil,fee,n0.1,n0.2,Rat.cast_zero,ENNReal.ofReal_zero,
    sum_const_zero,zero_add,exists_false,or_false,reserve]
  split
  · unfold fullCost
    apply ENNReal.one_le_ofReal.mpr
    rw [← Rat.cast_one, Rat.cast_le]
    exact le_add_of_nonneg_left h
  exact bot_le

theorem bounded (quiet : game.oth = pure false) (n : ℕ) : Bounded F game C n (sz:=sz) := by
  induction n with
  | zero =>
    intro t L es rel init past V _
    apply stopped_pay
    · intro d
      cases ((V d).proj F.x frame t es rel).player <;> rw [run] <;> simp
    exact fun _ => rfl
  | succ n ih =>
    intro t L es rel init past U ok
    cases t with
    | done => exact stopped_pay F _ game C L es rel init past U (fun _ => rfl) (fun _ => rfl)
    | ask q k =>
      cases e : frame q with
      | none => exact other_bound F game C L es rel init past U quiet ih ok q k e
      | some p =>
        rcases p with ⟨x,m⟩
        exact hash_bound F game C L es rel init past U ih ok q k e
    | sign m k =>
      cases L with
      | zero => exact stopped_pay F _ game C 0 es rel init past U (fun _ => rfl) (fun _ => rfl)
      | succ L => exact issue_bound F game C L es rel init past U ih ok m k

/-! ### From the prefix estimate to the posted estimate -/

def revised (f : CoreState) (n : ℕ) :=
  states F.x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n
/-- The reward (2): summed fees and the union of the tests at the replayed observations. -/
def reward : Reader.Reward Message _root_.Alias29.Digest.Answer where
  hit f := ∃ i, F.test (revised F pg c f n i) (d i)
  fee f := ∑ i : Fin n, fee F (revised F pg c f n i)
def player (t : Tape n) := ((V t).project F.x pg [] (fun _ => false)).player

/-- The player does not depend on the charge beyond the coordinate vector. -/
theorem player_eq (J : Gauge K) (h : J.x = F.x) : player F pg V = Meter.player J pg V := by
  unfold player Meter.player
  rw [h]

theorem active_eq (b e : List _root_.Alias29.Digest.Answer) (safe : pg.Safe L)
    (y : State) :
    let l := c.prefixOf F.x frame (fun z => digestAt y.core z.1 z.2) (signedAt y.core)
      n pg [] (fun _ => false) L
    finalPay F d game (b++e) False y l = Stopped.Reader.active game (reward F pg d c) b e y := by
  intro l
  let reads := revised F pg c y.core n
  have eq (i : Fin n) : l[i.val]? = reads i := by
    unfold l
    rw [public_prefix]
    exact (states_eq _ _ _ _ _ safe i).symm
  unfold finalPay Stopped.Reader.active
  simp only [eq,false_or]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · have h : ((∃ i, F.test (reads i) (d i)) ∨ seenMain game.covered (b++e) y) ↔
        (seenMain game.covered (b++e) y ∨ (reward F pg d c).hit { y.core with otherBad := false }) := or_comm
    exact if_congr h rfl rfl
  rfl

local notation "AA" => player F pg V
local notation "RR" => fun t : Tape n => reward F pg t (V t)

theorem fixed_pay (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (timed : Timed V 0) : FixedLists (fair n) game AA n L row RR := by
  intro b e _ _
  let y : State := initSt b e
  have bound := bounded F game (b++e) quiet n pg L [] (fun _ => false) y False V timed
  have he : ¬ seenMain game.covered (b++e) y := by simp [y,initSt,seenMain,emptyCore]
  rw [reserve,if_neg (by simp [he])] at bound
  refine le_trans ?_ bound
  unfold pathAvg
  apply avg_mono
  intro t
  unfold path EV
  apply expectedValue_mono
  intro z
  exact (active_eq F pg t (V t) game L b e safe z).symm.le

/-- (3) of ReaderFees §2: the variable-fee reward has the posted estimate of `Meter.posted_pay`. -/
theorem posted_pay (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (timed : Timed V 0)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L ((RR) t)) ≤
      avg (fair n) (Stopped.Reader.posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (fixed_pay F pg game L V row safe quiet timed)

/-- The zero charge: every hypothesis of `Charge` is satisfiable. -/
def Charge.zero (x : K × Coord → Label) : Charge sz K where
  x := x
  g _ := 0
  test _ _ := False
  nn _ := le_rfl
  le_f _ := floor_nonneg
  le_c _ := by simp [Law.ev, flag, Menu.c, Menu.f]; norm_num
  free _ _ := ⟨rfl, fun _ h => h⟩

#print axioms local_add
#print axioms fresh_move
#print axioms bounded
#print axioms player_eq
#print axioms posted_pay
end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter.Var
