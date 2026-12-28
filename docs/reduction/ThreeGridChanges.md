# Seven changes to the three-grid book

Paper port specification. These snippets give definitions and interfaces, with the open namespaces of [Grid](../../src/Uniform2754ChainThreeGrid.lean), [Slots](../../src/Uniform2754ChainThreeSlots.lean) and [Opening](../../src/Uniform2754ChainThreeOpening.lean). They have not been typechecked. Use classical decidability. Write j : Fin 44, s : Fin 3, hj : j.val ≤ 27, g : Fin 3 ↪ Fin n, k : Fin 3, u : Fin 64, p : Atom n, lit : Fin (n+1) → Bool, i : Fin (n+1), T : Directions. Set b := alignedStart j. The inserted label is 0 and original label h is h.succ. Use the original owner, lit fixed point, atom grants and one Menu per (row,j,k,active proof,s) throughout.

**Order of evaluation.** Choose the witness plan in §5 and projected histories in §3. Intersect the old guides with both predicates, then trim. Use §1 on marked roles, §2 on the near role and §3 with the override in §7 on other cold labels. Tighten at b and apply §4 in the opening sum. Carry the named B count from §6 into the first rolling step. Every fee and every covering inequality must use these same choices.

## 1. Marked resize

Match [assign](../../src/Uniform2754ChainThreeAssign.lean) in order. The marker generation locates the site. Leave the Visit grade untouched.

```lean
def generation (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (p : Atom n) : Fin (n+1) → Option ℕ :=
  Fin.cases none fun h =>
    if h = g 0 then some (Ordinary2754.Triple.far s)
    else if h = g 1 then some 1
    else if h = g 2 then none
    else match p with
    | ⟨_,none⟩ => none
    | ⟨e,some (l,⟨v,_⟩)⟩ =>
      if h = l ∧ 0 < e.val ∧ e.val ≤ remaining j then some v.val else none

def massAt (v : ℕ) (S : Finset Seed) := exactRate v S * 2^46

def reprice (a : Option ℕ) (S : Finset Seed) (c : Coins.Account) :=
  match a,c with
  | some r,.marked v _ => .marked v (massAt (v.date+1+r) S)
  | _,_ => c
```

Use [Resize](ThreeGridResize.md) on the smaller supports. Preserve the extra's actual generation even when it exceeds the grade by one.

## 2. Departure credit and dormant image

For a common departure site v use the cheaper valid account. The near role instead has a forced image. Write t=j.val+1, a=Ordinary2754.Triple.near s and c=t+a. In the following code S₀ is the original assigned near support at the target tape, **before** the row filters. Enumerate distinct old prefix codes, with a common indexing for all subrows.

```lean
def departAt (b v : ℕ) (S : Finset Seed) : Coins.Account :=
  if again v (massAt v S) ≤ massAt b S then .ordinary (.gone v (massAt v S))
  else .ordinary .fresh

def prefixCode (c : ℕ) (x : Seed) : ℕ :=
  x.1.val * 2^c + ∑ d ∈ Finset.range c, (bitAt x.2 d).toNat * 2^(c-1-d)

def nearImageSeed (j : Fin 44) (s : Fin 3) (T : Directions)
    (S₀ : Finset Seed) (x : Seed) : Seed :=
  let t := j.val+1
  let c := t + Ordinary2754.Triple.near s
  let r := ((S₀.image (prefixCode c)).filter (· < prefixCode c x)).card
  let y := Sibling (goal 0 T) j.val
  let start := siteAt (((y.val : ℤ) - (r : ℤ)) * 1025^t)
  (start, fun l =>
    let d := 45-l.val
    if d < t then r.testBit (t-1-d)
    else if d ≤ c then bitAt T j.val else x.2 l)
```

Since 2·1025 ≡ 1 modulo 2049, the new origin and first t turns place the seed at y. There are at most ceil(64·2^c/2049)≤2^t codes. The old turn at c is forced, so the rank and the suffix after c recover x. For the auxiliary **ticket**, use target owner and target turns before j, complement its turn at j and use the same turns as the encoded seed from t. Keep old ranks and terminal data. This gives equality of normalized paths from t, and agreement with the original dormant path from c+1. Use the original seed for membership and the image only for the comparison tail and fee. Follow [Gone](ThreeGridGone.md) from estimate via byEstimates, including the adjusted tail and quotient arguments. An encoded seed need not satisfy the old observation.

## 3. Pooled trace and last credit

```lean
def projectView (j : Fin 44) (T : Directions) (i : Fin (n+1))
    (d : ℕ) (v : View) : View :=
  ⟨v.visit,v.send,fun _ =>
    i ≠ 0 ∧ d < j.val ∧ ¬v.visit ∧ v.covers (!(bitAt T d))⟩

def projected (j : Fin 44) (T : Directions) (i : Fin (n+1))
    (X : Trace b) : Trace b := fun d => projectView j T i d.val (X d)

def flags (X : Trace b) :=
  Finset.univ.filter fun d : Fin b => (X d).visit ∨ (X d).send ∨ (X d).covers true

def lastCredit (hb : b ≤ 28) (X : Trace b) (S : Finset Seed) : Coins.Account :=
  if h : (flags X).Nonempty then
    let d := (flags X).max' h
    let v := d.val+1
    if (X d).visit ∨ (X d).send then departAt b v S
    else .marked ⟨d.val,0,0,by decide,by omega⟩ (massAt v S)
  else .ordinary .fresh
```

Use the projected trace X. Retain the direct flags even on skips. A last cold send gives difference twice the oriented unit, a visit gives the unit, and an outer-only contact is the grade-zero marker. See [Pooled §2](ThreeGridPooled.md). Use lastCredit only on original fresh accounts of ordinary nonroles or the inserted label. Never use it on an extra marker. The inner witness test below does not add a flag here.

The common local pricing expression is as follows, with G := assign j s hj g k u p lit i and S the trimmed set from §5. In the near branch G.support T is S₀. The same expression defines adjusted pool seeds, initial account and density before applying the opening sum.

```lean
let nearLabel := i = (g 2).succ
let E := if nearLabel then S.image (nearImageSeed j s T (G.support T)) else S
let c := G.account T
let c' := if G.hot then c
          else if nearLabel then Coins.Account.ordinary (.gone (j.val+1) (massAt (j.val+1) E))
          else if c = .ordinary .fresh then lastCredit hb X E
          else reprice (generation j s g p i) E c
let account := resize b E c'
Idle.debit E.card account b l (exactRate b E)
```

For a nonempty cold support the account above is the one used for the proof. On empty supports [resize](../../src/Uniform2754ChainThreeTight.lean) handles hot and cold. Use the original codes, and the same owner and terminal multiplicities.

## 4. Honest first use

For this version delete A on far, middle and encoded near and on ordinary and carrier exits at most four turns before the cut, including the cut. No deletion on extras is required. The last test reads the record even if departAt chose fresh. Pass the resulting permission to the existing opening fold, including its set version.

```lean
def lateExit (X : Trace b) : Prop :=
  ∃ d ∈ flags X, b ≤ d.val+1+4

def denyA (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (p : Atom n) (i : Fin (n+1)) (X : Trace b) : Prop :=
  i = (g 0).succ ∨ i = (g 1).succ ∨ i = (g 2).succ ∨
  (generation j s g p i = none ∧ lateExit X)

def options5 (hot : Bool) (deny : Prop) :=
  (Opening.options hot).filter fun l => l ≠ Lane.a ∨ ¬deny

def step5 (hot : Bool) (deny : Prop) (r : Lane → ℚ) (f : Census → ℚ) (z : Census) :=
  ∑ l ∈ options5 hot deny, r l * f (Opening.update l z)
```

In lateExit the last recorded site u=d+1 has b−u≤4. When j=b−1 the miss precludes a visit or successful send there, but a failed send is still a flag. In general the inclusive test also covers u=b. A cold visit or send is Released with bound two at u. For an outer marker u<b, one more turn gives a release of bound four. Use ageDemand and limits as in [Empty §3](ThreeGridEmpty.md). For roles use absentVisit and the encoded sibling. Replace startSet by its intersection with the pointwise options5 test. At the cover step use restore and Lane.honest on actual compatible backward assignments, before taking the larger census sum. This is essential since the unrestricted formal opening sum contains impossible A choices.

## 5. Inner witness on original passes

Use [Inner](ThreeGridInner.md) with a finite plan. Index W by dates strictly before j to avoid paying duplicate plans elsewhere. Let X be the projected record family and Y the physical record of a single helper.

```lean
abbrev Plan (n : ℕ) (j : Fin 44) := Fin j.val → Option (Fin n)

def innerOK (W : Plan n j) (T : Directions) (i : Fin (n+1))
    (Y : Trace (alignedStart j)) : Prop :=
  ∀ d : Fin (alignedStart j), ∀ h : d.val < j.val, ∀ a : Fin n,
    W ⟨d.val,h⟩ = some a →
      (i = a.succ → (Y d).covers (bitAt T d.val)) ∧
      (0 < i → i < a.succ → ¬(Y d).covers (bitAt T d.val))

def outerOK (W : Plan n j) (X : Fin (n+1) → Trace (alignedStart j)) : Prop :=
  ∀ d : Fin (alignedStart j), ∀ h : d.val < j.val,
    (W ⟨d.val,h⟩).isSome = true → ∃ a : Fin n, (X a.succ d).covers true

def directSlot (v : Fin (n+1) → View) : Slot (n+1) :=
  ⟨∃ a : Fin n, (v a.succ).visit, Fin.cons False fun a => (v a.succ).send⟩

def schedule5 (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) (W : Plan n j)
    (X : Fin (n+1) → Trace (alignedStart j)) (t : ℕ) : Demand (n+1) :=
  if h : t < alignedStart j then
    let v := fun i => X i ⟨t,h⟩
    if l : t < j.val then
      if (W ⟨t,l⟩).isSome then .miss (directSlot v) else .pass (directSlot v)
    else if t = j.val then .miss (directSlot v)
    else if e = 0 ∨ t < j.val+e then .pass (restarted g v)
    else if t = j.val+e then .miss (restarted g v)
    else .skip
  else .skip
```

Use this local support in both membership and pricing.

```lean
(G.support T).filter fun x =>
  let Y := recordView k u T x (alignedStart j)
  projected j T i Y = X ∧ innerOK W T i Y ∧
    hits (alignedStart j) T x = G.hot
```

Here X is the single projected record at i. At fixed head use T=extend r. In the catalog and grid take the image of projected records once per label, filter by nonempty local support, then require outerOK on the product. Sum once per W outside that product. The rank factor uses schedule5. For direct service take none. Otherwise choose the least inner witness. The direct miss forces all ranked sends to fail, so the choices are unique on a successful physical draw. The original miss at j is still relaxed to a direct miss. The inserted carrier has no role in an original pass. A new choice of Menu depending on W would change the interface and is not part of the construction.

## 6. Named B at the first transition

Use the [second-word exclusion](ThreeGridSecond.md) only at aligned misses b=j.val+1. Keep the same Menu, including the same policy and BinBound supply, as before. In the [opening](../../src/Uniform2754ChainThreeOpening.lean) sum carry one more count alongside the census. For each initial lane assignment z at such a miss let l count the three named labels in B. Otherwise put l=0. In the fold start at zero and add one exactly for an assignment of B to a named label at an aligned miss. Leave options5, local fees and Colors.scale unchanged.

With the [shape convention](../../src/Uniform2754HighLoadCarrierAccept.lean) the following is Lean-shaped notation for the count and first table.

```lean
def namedB (j : Fin 44) (g : Fin 3 ↪ Fin n) (z : Lanes (n+1)) : ℕ :=
  if alignedStart j = j.val+1 then
    (Finset.univ.filter fun a : Fin 3 => z (g a).succ = .b).card
  else 0

def firstPrice (l : ℕ) (B : Census → CarrierAccept.Shape → ℚ)
    (p : Census) (σ : CarrierAccept.Shape) : ℚ :=
  let w := CarrierAccept.unitOf σ
  if l + w.early ≤ w.marks then B p σ else 0
```

For the terminal function of the fold, use the same rolled expression with `firstPrice l (W b)` in place of `W b` **only at b**. Equivalently precompute four continuations at the cut from the same suffix starting at b+4. A positive l still admits all shapes with enough late marks. This is a count test, so the upper can retain a late mark on a different label. It never asks the policy to predict the lane choice.

**Cover argument.** Apply [restore](../../src/Uniform2754ChainRepairPhysicalBackward.lean) also to the tail to obtain honesty at b+4. For any named label counted by l, [advances](../../src/Uniform2754ChainRepairPhysicalPoolRule.lean) gives either a late operation or idle with next A, since b≤28. The second case contradicts §2 of Second on the assigned path. Distinct labels give distinct late marks, hence l≤marks−early. Impose this inequality on the first leg of the actual compatible witnesses before enlarging to abstract legs. The constraint is constant on each shape, so it survives stripping, grouping and the injection into bins. In the [supply argument](../../src/Uniform2754HighLoadCarrierSupply.lean) for this restricted first family, a rejected shape has an empty family and each accepted shape uses the original BinBound. All succeeding blocks use the original bound. Equivalently restrict the first sum of nonnegative contributions to the admitted shapes before applying the bound shape by shape. One cannot assume firstPrice satisfies the original unrestricted BinBound. No change to the physical path, rank law, assignment of roles or terminal table is needed.

## 7. Credit a selected silent inner exit

Use the same plan W, all filters and the projected flags from §§3 and 5. No extra record is needed. For a cold original nonrole on an ordinary fresh guide, take the last slot d at which W selects that label. If it exists and the label has no projected flag at or after d, use the ordinary departure rule at u=d+2. The following test uses the actual label index including the carrier offset.

```lean
def silentSites (j : Fin 44) (W : Plan n j) (i : Fin (n+1)) (X : Trace b) :=
  Finset.univ.filter fun d : Fin j.val =>
    (∃ a : Fin n, W d = some a ∧ i = a.succ) ∧
    ∀ f ∈ flags X, f.val < d.val

def credit7 (j : Fin 44) (W : Plan n j) (i : Fin (n+1))
    (hb : b ≤ 28) (X : Trace b) (S : Finset Seed) : Coins.Account :=
  if h : (silentSites j W i X).Nonempty then
    let d := (silentSites j W i X).max' h
    departAt b (d.val+2) S
  else lastCredit hb X S
```

Replace lastCredit by credit7 **only in its existing branch** in §3, including the adjusted pool and grid fee. In that branch also disallow A when some d in silentSites satisfies b≤d.val+2+4. Combine by disjunction with the previous denial. The new test applies even if departAt chooses fresh. The carrier cannot be selected. Preserve the role, extra marker and hot branches. In particular an earlier outer flag does not override a later selected silent exit.

**Physical justification.** Put v=d+1. We have u=v+1≤j.val+1≤b. At a fixed target let β be the target turn at d and σ=1−2β. Write Δ for helper minus target at v, modulo 2049. The selected inner covers child β of the sibling, by innerOK. Its two children in coordinates relative to twice the target site at v are 2Δ and 2Δ+1. Therefore 2Δ+a=2σ+β for some bit a. The visit alternative Δ=σ is ruled out by the absence of flags. The other alternative gives 2Δ=σ.

At v write γ for the target turn and c for the helper turn. The relative site at u is σ+c−γ. If γ=β one of the two children is the sibling, giving a recorded visit or send at v. If γ≠β the two possible differences are zero and σ. Zero at the cut contradicts coldness. Zero before the cut forces a visit or send from that centered parent on the very next step, again a retained flag. Hence every seed in the nonempty filtered support has **the same site at u**, of signed difference σ. This is the actual helper path in a physical draw. It requires neither a change of the turn nor an auxiliary inserted seed.

The argument holds on every subset of the filtered support, so the ordinary [departure readiness proof](ThreeGridGone.md#1-recorded-visits) applies at u with release radius one. For a gap at most four the [first-use exclusion](ThreeGridEmpty.md) also follows directly. Through b+4 the absolute unrolled difference is between 1 and 511. This rules out Used and every now marker in the first word by the same interval argument as §6. Use restore on the actual lane assignment. This proves eligibility for the additional A deletion. The filter and u depend only on the plan, projected record and head, so terminal swaps do not change the decision.

See [Silent](ThreeGridSilent.md) for a physical example and the row comparison.
