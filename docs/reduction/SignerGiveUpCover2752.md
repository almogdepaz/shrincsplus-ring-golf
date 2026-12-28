# The give-up row cover restated for the 2,752 visit (T8)

This note restates the one condition left under `gives_up_joint_of_image_off`: `RowsCover` /
`RowsCoverOff` / `RowsCoverScan`, which is the `fresh_visit` field of `GiveUpJob.Reach`. The new
form is meant to be true. The note then sketches why a failing fresh place at a ready table is
covered by four stage rows. It builds on [SignerRowsCover2752](SignerRowsCover2752.md), cited as
RC below for its regions, lock rule and Lemmas A–C.

Status: paper, not refereed. Section 5 names every input the proof still takes.

## 1. Why the current form is false

`RowsCoverOff` is asked pointwise at every strongly ready table `x`. Its rows are fixed by `x` on
the locked set `lockedRun = base ∪ seed ∪ failed feet`, and it promises failure probability at
most `sumShare < 1.83·10⁻⁶` over the redraw. Where locked rows alone force a visit at a selectable
place to fail, the frame retries for every redraw, and the statement is false (CHECKLIST T8, the
25 Dec audit). On the route as written two things put such rows in the lock:

1. **Leaf rows in the base.** The repair in [LoopExitsNote §5](LoopExitsNote.md) freezes shared
   leaf rows in `base`. A leaf twin among frozen leaves then decides a tree shortage. Its measure
   (`2^-84.49`, or `2^-95.47` for the shared layers) has no slot: `eK` is full and `other` takes
   only per-attempt events (second read of §5, item 1).
2. **Bottom-up stopping with a carry-leaf read.** In the bottom-up order (owner, HT0, HT1, HT2), a
   record that fails at stage `l` has already read the carry leaf of layer `l+1`. That leaf lies in
   the tree the *next* stage searches, which a later place sharing that tree will build (26 Dec
   finding). So failed feet lock cells of trees that no failure ever tested.

## 2. What changes on the 2,752 visit

The 2,752 signer is the redesign. Its paid visit runs in **physical order HT2, HT1, HT0, owner**
(`PhysVisit.Visit4`; Redesign §Physical recurrence: HT2 outermost). Its selection is `select'`
with the exact exclusion `PhysSelect.excluded`, not `Digest.select` / `used`. Three consequences
follow:

* **The lock rule is the reached regions** (RC §2; Image §5: lock the blocks at indices 3 down
  through the first failed index, never unreached lower searches). A failed record `(q, s)` locks
  `C ∪ ⋃_{k ≥ s} Rₖ(αₖ q)`, where `C` is the common data: key, top tree, public key, seed, digest
  tape.
* **Where the carry comes from.** In top-down order, stage `k`'s carry is read from stage `k+1`'s
  output, which this attempt has already produced. The 26 Dec cross-read becomes a read into an
  *earlier*, already reached region. Whether the image reads any cell of a *lower* region before
  that stage runs (for example to form the message an upper stage signs) is condition (I2) of RC.
  It must be checked on the image. If such reads exist, they are exactly the cells §5(J4) treats.
* **What a selectable place shares** (RC Lemma B, which is image-free). For `select' mark fs a =
  some p` at stratum `i` (`i = 3` meaning fresh), the regions `Rₖ(αₖ p)` with `k ≤ i` are read by
  no record. Each region with `k > i` is the region of a record that *passed* stage `k` there, so
  by RC Lemma C it replays to success.

So no locked row is a row whose test the place still faces. Shared leaf rows need not be frozen,
and the base is `C` alone.

## 3. The restated cover

Write `ReadyStrong'` for the strong readiness of the 2,752 loop. It is `ReadyStrong` with the
history of `select'` and the lock rule of §2 in place of `lockedRun`: `good x` (no key event),
`|fs| + k = 26`, and `Established` for these locks. Then:

**RowsCover2752.** For all `n k fs x` with `ReadyStrong' (n+1) (k+1) fs x`, every `a`, and every
`p` with `select' mark fs a = some p` at stratum `i`, there is a `v : FreshRetry.Visit (D → W)`
such that

    ∀ w, retried (frame (job mark visit) s n fs (lock fs) x (a, w)) = 1 → v.fails w.

It has no disjointness premise: Lemma B replaces `FootAvoidsFailedOff`, `FootMissesSeedOff`,
`ScanMissesBase` and `FootAvoidsScan`. The base is `C`. The T8 objection does not apply, because
by §4 a row of `C` reaches a stage only through `Row.init` (the carry and other outside words), and
`Row.le` holds for every init. No configuration of `C` at a good key makes any stage fail with
probability above its row bound. The key event's own failure modes (top tree, public key) are in
`lost`, which `good x` excludes.

## 4. Proof sketch: the four rows and the inclusion

Fix the data of §3. Write `g_w = paint (lock fs) x w` for the table the attempt sees.

**Rows for the fresh tail `k ≤ i`.** Stage `k`'s offer queries form a set `Oₖ(p) ⊆ Rₖ(αₖ p)`.
The offer index is in the header, so these are distinct. Let `size = |Oₖ(p)|`, `Table size = Oₖ(p)
→ W`, and `Prefix` = all other coordinates of `w`. Then `split : Ω ≃ Prefix × Table size` is
`Equiv.sumArrowEquivProdArrow` along `Oₖ(p)`. Next:

* `address` is the scan's offer order given the prefix.
* `policy` is the stage's acceptance rule.
* `init` is the stage state at scan entry. By RC Lemma A, `init` depends only on `x` on locked
  cells, on `a`, on `w` on the regions of stages above, and on `w` on `Rₖ(αₖ p) \ Oₖ(p)`. All of
  these are prefix, or outside the addresses.

Because `Rₖ(αₖ p)` is unlocked (Lemma B), `g_w = w` there. So the scan reads fresh uniform
addresses, which is what `Row.le` needs. Set `short` to stage `k`'s shortage on `g_w`:

* For the HT rows (`k = 3, 2, 1`, `FreshRetry` rows `k`), this is `TreeBad` of the stage-`k` tree.
  The whole tree region is unlocked, so the *unconditional* case of
  [LoopExitsNote Thm 5.2](LoopExitsNote.md) applies ("`g_w = w` on the entire tree"). No `B_leaf`
  and no frozen leaves are involved, which gives `JoinTails.Cover (k−1)` and `pr short ≤ loss k`.
* For the owner (row 0), it is owner shortage or collision, with `owner_loss` from the coupling of
  [Owner coupling](FSOwnerCoupling2752.md) (`bad`, `F`).

**Rows above the stratum `k > i`.** Any valid `Row` will do, for example the fresh construction at
`p`'s address. The inclusion never uses them, and `Visit.le` only needs them to be rows.

**Inclusion.** Suppose the frame retries at `(a, w)`. By RC Lemma C, stages `k > i` succeed, so
the first failing stage `s` has `s ≤ i`. Stage `s` failing means one of the following:

* its offer scan stopped (the `E3`/`E4` exits of [LoopExitsNote §2](LoopExitsNote.md)), which is
  `(row s).stops`;
* or a tree exit (`E2`, `E5`, `E8`), which LoopExitsNote §§2–3 puts inside `TreeBad`, that is
  inside `(row s).short`;
* for the owner, failure gives `F = true` off `bad`, and `bad` lies in the row's `short` by
  construction.

So `v.fails w`, and `Visit.le` gives `pr ≤ sumShare`. The bound holds at every ready table.

## 5. Inputs still taken

* **(I1)–(I4) of RC.** These are the image facts: top-down stage order and exits, query
  localization, region disjointness, and address determinism of the HT stages.
* **(J1) The exit partition at the redesign caps.** The redesign changed the caps: owner offers
  1150000, HT0 limits 1100000/11800/2540. LoopExitsNote §§2–3 and its tables are computed at the
  old offers (722,181 / 898,520 / 1,090,041 / 1,328,199). The partition argument carries over; the
  numbers in `loss k` and the `other` sums must be recomputed at the new caps. The second-read
  corrections to §§1–4 (layer-0 headroom 0.038 units, the clash bound as a new instantiation)
  stand.
* **(J2) The §4.2B coupling premises.** View-determined non-adaptive selection, modulus agreement
  with `Fixed.short`, identification of the program's node values with the packed ones, and the
  leaf value function of the 2,752 signer (single at layers 0 and 3, doubled at 1 and 2,
  `VerifyPlan.candidate`). Main has no lemma tying `LeafAnswer.node` to the image's leaf routine
  (third read).
* **(J3) The owner coupling** of [Owner coupling](FSOwnerCoupling2752.md), for row 0.
* **(J4) Any early lower read.** If (I2) finds a stage reading a cell of a lower region before that
  stage runs, that cell is locked by every record that read it, without having been tested. For
  such cells, use the 26 Dec remedy: lock only the remainder `r mod CT` and use the remap
  `r + CT·((k + b) mod m_r)` per final leaf-row address, so each leaf atom is at most
  `1/m_r + 2^-256 < 2^-102`. Then a twin between two such leaves costs at most `2^-102` per pair
  *per attempt*, inside `other`. With at most 25 records, a tree has at most 25 such leaves, and
  `25·5` pairs times `2^-102` is about `2^-95`, under the free 7/8 of `2^-86`. This is only needed if
  (J4) arises.
* **The readiness transfer.** `ReadyStrong'`, `Established` for the reached-region lock, and the
  `preserves` / `unlocked` facts of the refresh. The lock rule is a stopping rule by RC Lemma A
  applied to each earlier attempt.

## 6. What the 2,752 restatement of the give-up chain then needs

The chain on main (`gives_up_joint_of_image_off`, `GiveUpJob.Reach`, `CandidateJob`) is phrased
with `Digest.select`, `used` and `lockedRun`. For the 2,752 visit:

* `locked fs` becomes the reached-region lock of §2, and `keep` stays as on main.
* `move_covers` and `fresh_covers` follow from RC Lemma A: a read is in a region of `p` (fresh if
  `k ≤ i`, locked otherwise) or in `C`.
* `fresh_visit` becomes RowsCover2752.
* `ready` becomes `ReadyStrong'`. `frame = Plan.frame` is RC §7.

The four `Reach` fields (`foot`, `full`, `outside_fail`, `outside_full`) become:

* `foot p s = C ∪ ⋃_{k ≥ s} Rₖ(αₖ p)`;
* `full p = C ∪ ⋃_k Rₖ(αₖ p)`;
* `outside_fail` and `outside_full` are RC Lemma A with (I2).

This is the next item.
