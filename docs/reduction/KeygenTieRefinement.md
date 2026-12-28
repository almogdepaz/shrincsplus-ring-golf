# Keygen tie: the HT3 image scan against `firstPass` and `recover`

Status: approach and estimate only, 28 December. Nothing here is proved. The model-to-machine
comparison in §2 is by hand, from `generators/ht3_image_2752.py` and `src/Top2752Scan.lean` /
`src/Top2752Recovery.lean`.

## 1. What is needed

`src/Top2752KeygenTie.lean` reduces `Keygen.Local` for `images2752`, and with it the keygen
moment bound, to the four fields of `Tie sk`. The state predicates `Seek` and `Pass` are ours to
choose.

| Field | Content |
|---|---|
| `picked` | None. Take `Pass T (.picked a b) w := Terminal 0x1148 w (some (narrow (a.val, b.val))) ∧ Saved w 0x1020`. `Terminal (some p)` is the state at the offer label, so the field holds with zero steps. |
| `first` | From `Seek ls z`, a SimRun of `firstPass (triples ls)` ending at the offer (picked) or at the `batch` label (retry), with the memory representing the outcome. |
| `retry` | From the `batch` label with memory representing `x`, a SimRun of `recover T x` ending in `Terminal 0x1148` with the narrowed pair, or the miss. |
| `leaves` | Last, with the `selfRun` bridge (`Uniform2752KeygenPath`). Not part of this note. |

`Top2752Narrow.root_narrow` shows that narrowing loses nothing on every root result.

## 2. Model and machine, transition by transition

The machine is one iterative routine over 823 frames (`META + 64 j`, one per heap node), with
lists of 32-byte slots (LO, HI, L, R, LABEL, TWIN). The model recurses on `Shape`. The call stack
of the model is the PARENT chain of the machine.

| Machine (labels) | Model | Agreement checked by hand |
|---|---|---|
| `seek`: not root, END ≥ LIMIT → `full` | `nextP` at a capped node returns `false` | Yes: LIMIT = START + 32·cap. The root has LIMIT = START and skips the test, as `firstPass` has no cap. |
| `full` with x7 = 0 → `batch` (HT3: no miss branch) | `false` propagates to the root without queries, then `decide1` gives `retry` | Yes. The machine jumps straight to the recovery and the model returns through the parents without queries, so a SimRun post of "at `batch`" carries up unchanged. |
| `seek` with LEFT = 0 → `tip`: nonce = (END − START)/32, HASH, `reduce` | `tipP T j es.length` | Yes. The triple is read at TRIPLES + 72·`leafOf j` (deep tips first). The header words must still be matched with `tipQuery` (packet lemma). |
| `join`, CUR = 0, x7 = 0 → descend into child LEFT + 64·(STEP & 1) | `fillP` with empty queue draws from the left child if `s` is even, the right child if odd | Yes, with `s = STEP` while CUR = 0. |
| `saved` → `resume` at PARENT; `have` scans the partner list from its START up to START + 32·(STEP/2 + STEP&1) | `newP j X Y s`: partners of the new entry X[s/2] (or Y[s/2]) among the first s/2 (or s/2+1) entries of the other list | Yes. The `min` with the partner length in `newP` is never active, because the partner has made exactly that many successful draws. |
| `scan`/`partner`: first partner with an equal LABEL; store CUR after it | the queue `q`, filtered by `agree j`, consumed in order | Yes, if LABEL = `x.toNat % 2^120 % modulus j` (the modulus of the parent, which is the node being filled). The label words are computed in `_pair` with `JoinLabelWords`. |
| `advance`: STEP + 1, CUR = 0 | queue exhausted; the next `fillP` step draws | Yes. Representation: CUR = 0 ↔ `q = []` and `s = STEP`. CUR ≠ 0 ↔ `s = STEP + 1` and `q` = the agreeing partners at or after CUR (possibly none). |
| `matched` at a non-root node: packet from x17/x18, HASH, `reduce`, TWIN scan of the node's own older entries, END + 32, then `resume` | `askP j l r p`, append the entry, return `true` to the parent | Yes, for the value. The twin scan sets x26 and both flags. The model has no flags: `St.twins` recomputes duplicates. |
| `matched` at the root → `offer`: x26 ≠ 0 → `batch`, else `selected` | `decide1`: `retry` if `l.twins ∨ r.twins`, else `picked` from the first queued pair | Yes, if x26 = 1 ↔ some list in the tree has a repeated full value. That holds because every insertion compares against all older entries of its list. |
| recovery: frames 823 → 2 by `addi x4, −64`; tips draw up to 5 (`tipsB`); joins continue lazily over the COMPLETE prefixes of their children (`batch_draw`, `moreB`); `finish_list`; `combine` pairs OUT × OUT of the children by LABEL, reuses an old slot with the same L, R (`old_pair`/`use`), else HASH (`useB`), up to STOP; `filter` keeps TWIN = 0 (`loneB`) | `batchDown T 822`, `batchNode`, `moreB`, `pairsB`, `useB`, `loneB` | Yes, in structure. One residual point: the model reuses by input indices `(li, ri)` and the machine by slot pointers `(L, R)`. These agree if pointer = START + 32·index in each child list, which the representation must carry. |
| root `combine` (x7 = 2): first LABEL match of the two OUT lists → `offer` → `selected`; none → `filter` → `miss` | `rootPick`: head of `pairsB 1` over the usable lists of nodes 2 and 3; `none` → miss | Yes. |

Points to settle before any Lean (the "math" stage):

1. **Fuel.** `fillP` has fuel `tl.cap + tr.cap`; the machine has none. Claim: at fuel 0 both
   children are at their caps, so the machine's next draw hits `full`, and the model's
   `pure (!q.isEmpty, h)` returns the same result. This needs an invariant: successful draws =
   number of entries in the children.
2. **Twin flag.** x26 = 1 ↔ `St.twins` over the whole tree, and a slot's TWIN = 1 ↔ its value
   occurs twice in its list. The second fact is what `filter` = `loneB` needs.
3. **Label.** LABEL of a slot in child list c = residue of its value at the modulus of c's
   parent. `agree` compares exactly these residues.
4. **Packets.** The tip header (nonce << 33, bit 128 of each node << 40+i) and the join header
   (HEADER word of the frame) equal `tipQuery` / `joinQuery` (kind, layer, index, level). The
   Uniform2754PackHdr* lemmas and `HT3Matched2752` identify the packet. Their generic form needs
   checking.

## 3. Approach

**Representation.** `Rep S st mem` for a shape `S` (node j) and a first-pass state `st`:

- frame j's START..END holds `st.es` slot by slot (value from LO/HI, LABEL as in point 3, TWIN
  as in point 2, L/R = START of the child lists + 32·(li, ri));
- for a join, STEP and CUR encode `(s, q)` as in the `advance` row, and the children satisfy
  `Rep` recursively;
- the static frame fields (LIMIT, MOD, LEFT, PARENT, HEADER, TRIPLE, OUT, USED, STOP) are those
  of the install (`Frames.Heap`, `Frames.Fields j`, HT3FrameRead2752).

For recovery, `RepH H mem` relates a `Heap` to all 823 frames, with `done` = COMPLETE and `use` =
the OUT..USED pointer list.

**First pass: structural induction on `Shape`.** For every `S` and `st` with `Rep S st`, at
`seek` of frame j, `nextP T S st` is simulated with this post:

- `(true, st')`: the machine is at `resume` (`saved` with x7 = 0) for j's parent, x4 = frame j,
  with `Rep S st'`;
- `(false, st')`: the machine is at `batch` with x7 = 0, with `Rep S st'`.

The join case is an inner induction on the fuel of `fillP`: one draw (the child SimRun from the
induction hypothesis), then the partner scan (hash-free `Steps`), then `askP` (one HASH). These
compose with `SimRun.bind`. Everything outside frame j's subtree is preserved by memory
separation of the frames and lists. The root is the same induction, ending at `offer`.

**Recovery: induction on the frame count.** `batchDown T n H` from frame n + 1 down to 2 is a
loop with invariant `RepH`. `batchNode` at a tip or a join is one batch: `HT3LoopFull2752.full`
already gives full → filtered for one nonroot batch as a SimRun over all answers. The root combine
is then `HT3RootReturn2752`.

## 4. Lemmas on main that each transition uses

| Transition | Reusable (generic in image and base unless noted) | Missing |
|---|---|---|
| install → first `seek` | `HT3Frames2752.run`/`keygen`, `Frames.Heap`, `HT3FrameRead2752.Heap.readback`, `HT3Descent2752.firstTip` | `Rep (init)` from `Frames.Fields` |
| `seek` → `full`/`tip`/`join` and descent | `HT3LaunchLiveDescent.Seeking.down`, `Seeking.left` (Mode-generic; check that they are not tied to `Loaded`) | a first-pass `seek` lemma from `Rep` alone |
| `tip` + HASH + `reduce` | `HT3FirstEntry2752.exact_run` (first query only), `HT3LaunchOffer.AppendTip.offer` | the general tip at any nonce as a SimRun on `tipP` |
| `matched` + HASH + `reduce` + twins + `saved` | `HT3Matched2752.run`, `insert`, `fresh` (SimRun on `hQuery`, `Matched.Blocks`), `HT3MatchedFields2752.Fresh.twin`, `Fresh.fields`, `HT3LaunchLazyTwins2752.Ready.exact_scan` | `Rep` update: appended slot = `askP`'s entry |
| `resume`/`have`/`scan`/`partner`/`advance` | `HT3FirstReturn2752.resume`, `HT3MatchedSeek2752.partner`, `HT3LaunchLazyEntry.Entry.range`/`scan`, `HT3LaunchLazySearch.Entry.found`/`exhausted` (Mode- and frame-generic) | CUR ↔ queue lemma (`newP` filtered by `agree`) |
| root `offer` (first pass) | `TopCall.Code.offer`, `HT3RootReturn2752.offer` | x26 ↔ `St.twins` |
| recovery batch at one frame | `HT3LoopFull2752.full`, `HT3LoopRun2752.run`, `HT3LoopCost2752.finish`, `HT3FinalWalk2752.walk`, `HT3MatchedUse2752.batch`, `HT3MatchedNext2752.next`, `HT3FinalLists2752` | `batch_draw`/`moreB` in generic form (`HT3PendingDraw`/`PendingScan` are frame 2 only); `RepH` ↔ `Loop.Input`/`Loop.Post` |
| root combine | `HT3RootReturn2752.offer`, `accept`, `miss`, `HT3FinalPair2752` (`FinalPair.Pick`) | `rootPick` ↔ `Pick` |

None of the HT3 predicates relates memory to `St`, `Half` or `Heap` (`Loop.Live` uses pointer and
TWIN lists, and `FinalPair.Pick` uses `Option Pair`). The lazy-mode Launch/Lazy files run under one
fixed hash and specific frames (64, 128, 256, 260, 520, 521, …). They are usable only where a
lemma is a hash-free `Steps` fact, which their search, descent and twin lemmas are.

## 5. Estimate

| Part | Lines (estimate) |
|---|---|
| `Rep`, `RepH`, separation lemmas, `Rep (init)` from the install | 600 |
| tip transition (SimRun on `tipP`), packet identity | 400 |
| matched transition (SimRun on `askP`), `Rep` append, twin flags | 600 |
| scan/advance: CUR ↔ queue, label = `agree` | 500 |
| `nextP`/`fillP` induction, fuel, root and `decide1` | 700 |
| recovery batch at one frame against `batchNode` (reusing `HT3LoopFull2752`) | 1200 |
| `batchDown` loop, `rootPick`, miss | 600 |
| step and cycle allowances (`hm`, `X` per phase) | 300 |
| **Total** | **≈ 4,900**, in about eight parts of at most 800 lines |

The cycle allowances are not a constraint. Each phase is bounded by fixed per-slot prices
(`scanCost_bound`, `Transition.bound`, `HT3LoopCost2752`), and the total sits far below
`CYCLE_LIMIT`.

Order: points 1–4 of §2 as small Lean lemmas first (they decide whether the model needs a
change), then `Rep` with the tip and matched transitions, the induction, and recovery last.
