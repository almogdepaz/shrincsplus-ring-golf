# Obligations for a proved ledger at the candidate (K = 5713)

Status, 25 December: paper, one author, partly cross-checked. This page lists what stands
between the current state and a proved security ledger for the 2,752-byte candidate
(K = 5713, T = 75723). Every figure here is a conditional price or a target. None is booked,
and none is in Lean unless a file is named. See [the project checklist](../CHECKLIST.md) for
what is on main.

## Verdict on K

Keep K = 5713 and the hypertree split for this proof attempt. The room does not come from
squeezing the old control figure (+43.94 μG conditional). It comes from using the Product
positive-part argument on the 40 `Band.fields` cells only (16 × q 6–27, 32 × q 9–26) and the
aligned detailed mean on the other 44 cells for both sums. The weakest link is not K. It is the
physical input R: the pinned block charge and the common receipt below.

## Two named statements

### Pinned block charge

Fix k, n, j, a legal tile list g, an assignment (reused owners identified), a window and a right
branch. Experiment: uniform target r, independent uniform helper tickets; at each r the marked
owners are drawn conditional on their prescribed occupied sites (all sites jointly for a reused
owner; zero-mass fibres give zero), the rest independently uniform. For a block b let G_b be
the indicator of the remaining `restPrefix` and side tests from day 4b through the guard,
retaining every pending obligation opened earlier. For every positive entry-history slice H used
by the reduction, with c its clipped count and v nonnegative, increasing and satisfying the
next-boundary `exitChecks` for the actual continuation on the required refined slices:

    E[ G_b | H ]  ≤  Σ_l λ_l · E_{w ~ jointCell(k, b, s_l.z)} [ Σ_a ρ_l(targetKey b (readWord b w.1), a) · (B_l.plan q v a).pay(outcomes k w.1 (4b) w.2) ]

The right-hand experiment is the usual uniform unpinned population on the slot history; each
s_l satisfies `Slots` at c; the λ_l, ρ_l, fees and phases are exactly the priced rows (ordinary,
plus each single warm prepaid day shifted by 2; paid masks include zeroing the forbidden day).
All λ and kernels are fixed in advance, not fitted to G. If the boundary interface drops pending
tests, they must be shown to be dominated by the same charges; a pending test on the exit
boundary must be controlled under that same test, not only measured on the union of cells.

This is the missing inequality for the "three" and "complete" rows. It is not a pointwise bound
on a realised event, and the ordinary `exitChecks` on a larger cell does not imply it on a
selected subset: it needs measurability on each next exit cell or a refinement that is stable
under the conditioning. The mixed-quote lemma prices only the right-hand side. On the Lean side,
`MarkerStep` and `Replay.Markers`
([OrdWindowStep](../../src/Uniform2754HighSourceOrderedEventOrdWindowStep.lean),
[OrdWindowModel](../../src/Uniform2754HighSourceOrderedEventOrdWindowModel.lean)) are definitions
used as hypotheses; nothing proves them for the physical experiment, and `fixed_block`
([OrdBellmanBlock](../../src/Uniform2754HighSourceOrderedEventOrdBellmanBlock.lean)) assumes
start-of-block status.

### Common receipt

Put U = 10⁶. Fix one physical law (the same Event, First, `deepAt j`, uniform bucket × ticket,
`occurrenceCost` with its unit cap, `commonPrice`, positivity, `edgeCut` and rounding). There
exist a guide and rationals F, Y, C, G, E, D, with witnesses holding simultaneously:

| Bound | Covers |
|---|---|
| U · tableCost(posted(netComputed guide) 26) ≤ F | layers j = 28..31, loads 3..28 (the 0.123 is outside F and charged once in ℓ) |
| totalCost tripleRows ≤ Y | j = 1..27, loads 4..28, a complete cover of length 3 |
| totalCost otherRows ≤ C | j = 1..27, loads 4..28, minor (length 4–9) and long (length ≥ 10) |
| totalCost gapRows ≤ G | j = 1..27, loads 4..28, deep and not complete at horizon 11 |
| U · Edge.late ≤ E | j = 32..43 |
| U · largeBill(during deepRate) ≤ D | loads above 28, all layers |

with ℓ = F + 0.123 + Y + C + G + E + 9.199 (the 9.199 is layer 0, `Edge.checked`) and the two
K-ledger tests applied to that ℓ and D. The common object is the priced physical measure and its
exhaustive partition, not one schedule that maximises every term; the guide occurs only in the
first bound. If only a joint cap on Y + C is available, take Y and C equal to the actual totals.
No per-load re-booking is needed.

The partition is exact in Lean as it stands (read from main on 25 December by a second reader):
on j = 1..27, loads 4..28, `totalCost exactRows = totalCost tripleRows + totalCost otherRows +
totalCost gapRows` as equalities
([ChainPhysicalInvoiceSplit](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean)), with the
priority order shape 3, minor, long, gap. Loads ≤ 2 are zero; load 3 on j = 1..27 is in no row
group and is proved to cost at most 0. No (load, layer, class) is covered twice or left out. A
cell whose shortest complete cover has length 10 is in long (class 6 in the `Sizes` numbering),
so a table that prices classes 0–6 together must put class 6 under the long certificate.

## Boundary repairs for the three and complete rows

Both repairs are valid for a fixed target path; neither needed averaging over target turns.

- Gap 5 (the last day of a block): one synthetic last-day outcome with a = 2^(i₀−10) covers the
  three marginal atoms for every fixed target with fresh left turns since the pin. Measured over
  all cells: no cost in aggregate against the earlier whole-block figure (individual cells can
  rise).
- Gap 4 (a marker ten days after entry): uniform bounds 1/511 (send-capable alias) and 1/255
  (the one possible child alias at t + 1) at pin lag 10; 1/1023 and 1/511 at lag ≥ 11; 1/1024
  unpinned. The proof conditions on the last observation before t and counts admissible strings;
  an exact integer sweep confirms the maxima (reproduced by a second reader with own code). It
  bounds the off-centre alternate, not an ordinary on-centre send at earlier lags, and the child
  alias cannot occur on centre. Scope: whole logs with the owner off centre, fixed path and
  ranks, earliest site pin T, t < j, T − t ≥ 10, T ≤ 45; any further condition must preserve
  those fibres. It does not cover conditioning on earlier Immediate witnesses that split logs.
- Conditional price with both: three + complete ≤ 2212.071781 μG against an allowance of
  2246.779907 for the pair, so ℓ ≤ 4936.151870 in the receipt. A more conservative fallback
  (history distinguishes last send from visit) gives 2444.842853 and ℓ ≤ 5168.922942, over the
  old pair allowance but still inside the 40 + 44 comparison if D ≤ 836.85.
- Reproduction: the 2212.071781 total has been obtained by three code bases (the referee's replay, a second reader running it after reading it in full, and the note author's own engine with the rule implemented). Of it, 1982.01 is the unchanged engine; gap 4 adds 232.98, of which about 201 is one conservative choice (the full shifted warm amount on every warm row); gap 5 takes off 2.92. "Three" alone is over its own line; the result fits only as the pair.
- Onset block (block 1, days 4–7 of the released prefix; not its first block; unpinned): the local row that works for middle blocks fails there (an exact example at width 64, load 5; [Onset](Uniform2754WorkerThreeOnset.md)). A separate onset correction on top of the above prices the pair at 2217.608841, room 29.171066, ℓ ≤ 4941.688930. Scope: released onset, unpinned, no forbidden or earlier pending test, exit value increasing in the count.
- Working forecast for the pair, 26 December. The full shifted warm amount in gap 4 was conservative, not forced. For actual entry two days later a quarter of it suffices (a half on the day before the boundary at height 10), with separate payments for a repeat's adjacent resolution and for a site already exposed across a block boundary. With onset, gap 5, the retained gap 4 cold terms and those payments: paying both turn choices everywhere, 2150.003397 (room 96.776510); with the forced-turn restriction of [Turn](Uniform2754WorkerThreeTurn.md) (in prefix blocks the lag-ten owner forces the target turns to repeat before the last day, so the entry surcharge occurs only on the day before a boundary divisible by four, at height at least 8), 2001.235455 (room 245.544452, ℓ ≤ 4725.315544). Both totals have been reproduced by a second reader running the replay after reading it, and the forced-turn enumeration by his own recount (98,256 cases, no exception), so 2001.235455 is the figure carried. Of the drop from 2217.608841, 148.77 comes from the forced-turn restriction and 67.61 from the re-pricing of the two boundary cases, which stays a proposed charge until its continuation comparison is proved. A later correction to the projection note (a per-slice maximum over three mixtures) changes 457 rationals and no tick. Both are conditional on: composition of the conditioned rows, forbidden rows, owner counts, reused tests.
- Trial figure for the pinned case, 26 December, not carried. Two further notes price what the working forecast leaves out: [Uniform2754WorkerThreeRelease.md](Uniform2754WorkerThreeRelease.md) (the lag-eleven departure, +78.214117 for the centred case) and [Uniform2754WorkerThreeEntrants.md](Uniform2754WorkerThreeEntrants.md) (later entrants and simultaneous losses in whole prefix blocks, using the site bounds of [Uniform2754WorkerThreeReset.md](Uniform2754WorkerThreeReset.md); +9.871799 more). Together +88.085917, giving a trial pair of 2089.321371 and 157.458536 of room. It is conditional on delayed assignment, shared block entry and the residual count including overflow, and it does not yet include the off-at-cut case, virtual centres, residual padding, the forbidden block or the deeper joined tests. A second reader reproduced the figure exactly with the author's replay and with his own driver, and checked the joint-loss values by direct enumeration from the alphabet (all 195 cases agree; the joint value is never above the product of the single-day maxima). The joint-loss step itself is argued, not enumerated, and the replay still assumes the residual bound from the engine's matrix with fewer helpers, the padding bound, the site bounds of the Reset note, and the assignment and word hypotheses.
- Free blocks: for aligned, fully active, unpinned middle blocks a direct comparison with the abstract law holds for every load up to 28 ([FreeBlock](Uniform2754WorkerThreeFreeBlock.md), [TwoDays](Uniform2754WorkerThreeTwoDays.md)); the comparison against the same cell history fails on an exact example ([SameCell](Uniform2754WorkerThreeSameCell.md)), so the pinned block charge has to use the freedom in the choice of slots. The counting proof for gap 4 is in [History](Uniform2754WorkerThreeHistory.md). Pinned histories, forbidden rows and suffix conditioning are open.
- Known dependence: within a block, an Immediate on one day and a send-capable marker on the
  next are not independent (an example at k = 0, n = 4, j = 21 makes one certain given the
  other). The two component marginals must not be multiplied; a joint paid mask or an
  unconditioned preceding day is needed. This does not refute the combined bill.

With the 40 + 44 comparison and all refunds, the conditional room is at least +727.6 μG (pool)
and +1350.3 μG (high) at D = 569.156, and +94.05 / +716.77 at D = 1012.982.

A second reader's map of items 3 to 6 onto the notes (which clause each note covers, which clauses no note covers, and where notes disagree on a convention) is in [CandidateObligationsMap.md](CandidateObligationsMap.md). The same for items 11 to 13 is in [CandidateOrdinaryMap.md](CandidateOrdinaryMap.md). Items 7 to 10 and 14 to 16, with a check of every Lean name they cite, are in [CandidateReceiptMap.md](CandidateReceiptMap.md). Items 1, 2 and 17 are in [CandidateLawMap.md](CandidateLawMap.md).

## Ordered list

Grouped by proof dependency. "Writer now" means a Lean statement (possibly a conditional
interface) can be written today. "Paper" means the comparison has to be settled before a port.
Items 16 and 17 do not depend on the two numerical ledger tests.

| # | Item | Statement | Next step |
|---|---|---|---|
| 1 | Candidate law: support, tags, copies, draw, starts, words, group weights and clocks at K = 5713; selected acceptance distinguished from tag-inclusive acceptance; raw caps kept until an explicit scaling | known | writer now |
| 2 | Common receipt (above); export both raw deep bounds as a conditional theorem | known | writer now |
| 3 | H1 projection: `restPrefix` and sides to actual window histories through j = 26, 27 and length ≥ 11 aliases; reused pins kept joint; right-edge branches conditional on the target | target known | paper |
| 4 | Pinned block charge (above); the right-hand mixed padded lemma with ρ inside the target mix, including forbidden and overflow rows, no monotonicity on forbidden rows | known | paper; writer now for the right-hand lemma |
| 5 | Boundary rates: gap 4 needs a log-preserving partition at the last observation, gap 5 a fresh left suffix and the fixed-target synthetic outcome; check whether neighbouring witnesses refine either history | known | paper, then writer |
| 6 | H3–H5: joint multi-hit cones, class and tail closure, merged roots, departed-helper re-pins, multiplicative day fees with the warm shift. Highest risk among items 3–7 | local claims incomplete | paper first |
| 7 | Interior three and complete: cover actual shape 3, minor and long including length 10; certify exact weighted rows and total-only re-booking; no per-load legacy cap | known | writer now (aggregation) |
| 8 | Remaining low: gap rows, late and edge assembly; missing stops, prefix and tail bills; one guide for the posted four; 0.123 once | known | writer for assembly; paper for stops, prefix, tail |
| 9 | M1: combine items 2–8 into `smallBill deepRate`; apply `posted_deep`, `Repair.linear` and rounding | known | writer now |
| 10 | High D: conditional Deep; the physical ordered schedule and grouping with one selector; the same cut in `largeBill` | target known | writer for the conditional part; paper for the schedule |
| 11 | Ordinary one-row law: direction counts, masks, first entries, lane zero; actual activations under `FourStep.portion_full` in place of `ChainBins.arrivals`; no domination of the old row | known | writer now |
| 12 | Product comparison: positive-part induction on histories, quota and late-pair bound, quiet restricted guards, branch to scalar on first discard, chord and clipping; all refunds first | target known | paper |
| 13 | Band and grids: the 40 Product bounds including lane zero and the 44 aligned means, cell by cell; both sums on the same M1, columns and ceilings | known | blocked on inputs: the candidate tables are not on main yet. The input specification is [CandidateOrdinaryTables.md](CandidateOrdinaryTables.md) (paper inputs, conditional); a public contributor is writing the exact-arithmetic generator. Missing on main for it: the generated mean pack and a definition of the product recurrence |
| 14 | Excess and scale: marginal and distinct-place bounds on the same clipped law; short and weak hypotheses rechecked at candidate fuel; headers, paired high, tail, live clip, raw mean | known | writer for algebra; paper for the trial transfer |
| 15 | Window budget: M/s ≤ 40000, B/s ≤ 3200, B + P ≤ 3200, L + z + B + P ≤ 22451, then all nine windows. Closes the priced ledger only | known | writer now |
| 16 | Program connection: the sharpened failure predicate and service route, reference law, replay and charges, same-Q execution, actual images. A priced ledger supplies none of these | global target known | local comparisons open |
| 17 | Completeness and moment: indexed prefix resampling with the paid charge in the frame, the table H into `frames_tail`, stationarity and retention, candidate damage and cost, key split, cutoff and image transfer. Neither a fixed-hash rate nor a fixed-hash cost is a premise | known | writer now ([Uniform2752RetryH](../../src/Uniform2752RetryH.lean) is the first module) |

Checks already done on items 11 and 12 (paper and own code, 25 December): identifying or
dominating the existing `ChainBins.row` by the retained Product profile fails (a small explicit
example), which does not affect the Product proof from the physical law; first-entry accounting
holds on unrounded physical histories; the scalar boundary passes with an empty interior mask.

## Status against main, 26 December

**Upper inputs revision, evening of 26 December.** The revised [upper inputs](Uniform2754WorkerThreeUpperInputs.md) adds instruction-level traces of the count, half and seek loops, the upper callback PCs, the lower-field replays and the count-bank write checks. It also spells out the bucket, half, count and replay induction, with p < 412·2^28 taken from the paid fields. Its image checker covers:
- 16 PCs and 35 manifest labels;
- 130 inherited and 26 startup words;
- 6,352 count stores;
- all 5,062 offer gate, adjust and refuse exits, and 96 madd calls.

The assumptions are unchanged: fixed h, the local entry and paid prefix, fuel, and selection. A referee read is in progress. A referee verified p < 412·2^28, the launch loads, every offer gate, adjust and refuse exit, and the §7 counts. The new count induction over padded lanes is sound; its register steps inside aliased words are not traced. A further revision adds §5.3, which proves that the carry stays live through the offer and that the digits stay live until reveal, from the actual selector, menu, row and path bounds. A new [frame checker](scripts/Uniform2754WorkerThreeUpperFrames.py) scans 431 alias words and 6,761 instructions for stores, and checks 7,048 paths and 8,800 offers. Owner first-good at l = 0 holds on paper as Selection's first-accept. Its judge correspondence comes from §1 item 2 and §5.2: all three owner JALRs target 20ec. LowerInputs §4 then carries the successful history across at fixed p. In Lean, one paid owner offer is machine-checked. `SignHT0Owner.run` and `SignOwnerOfferRun.issued_bounded` give Run and Done from the PC, x3, the stored link, x2, a nonzero count, `Pair` and `OfferZero.Table`. `SignHT0Callback` covers the rest of the run from 0x2134: `drawn_iff`, `decoded`, the screen and status, preservation and restore. The traversal between offers, invocation-level first-good and replay are still paper.

**Paid register producers and ring stores.** [Upper inputs](Uniform2754WorkerThreeUpperInputs.md) §§5.3 and 6–7 now trace where the paid leaf registers come from. The coordinates routine runs from 1564 to 16d8, after the mark. It supplies x13 and puts lf1 and lf3 in x16 and x12; the metadata and digit block starts at 16dc. The trace also covers preservation across the reveal that runs in between. [Lower inputs](Uniform2754WorkerThreeLowerInputs.md) §2.4 adds a write-range table: all 44 ordinary ring store sites and the 3 HASH destinations leave p, the leaf words, d and the carry alone. The counts agree exactly with the loops, from synthetic inputs on two Python versions. These are paper results, conditional on the earlier signer frames, and synthetic counts do not by themselves prove reachability from a successful signature.

**Menu reads and the ticket.** [Lower inputs](Uniform2754WorkerThreeLowerInputs.md) §§3.3 and 7.1 list all 48 menu and chain loads, the 13 opening loads, and the 14 local stores besides x2 and x10. The new [MenuReads](scripts/Uniform2754WorkerThreeMenuReads.py) check confirms that, given the cache induction at a menu call, no load touches the ticket offsets +24, +32 or +40 before opening. It covers all 64 cut pairs on three full menus. This answers an independent reader's unchecked offset point; it rests on synthetic inputs and is paper only. Still open: whether the opening itself depends on the ticket, and the induction from signer entry across retries.

**From signer entry to an issued opening (refereed).** The new [signer visit](Uniform2754WorkerThreeSignerVisit.md) note starts from an actual loaded sign run that returns some bytes on sk, m and h. §§2–5 discharge the entry assumptions of the lower inputs §4. That covers `Chosen`, every live skip, paid and retry case with the earlier misses, the owner frame, and the 180 last writers and bytes. §6 runs the prefix induction across visits at each address, with one good final offer per successful invocation. §2.2 shows that a successful sign implies the actual keygen output on the same sk and h, with ordered top and identical tree requests, and needs no global termination premise. The [script](scripts/Uniform2754WorkerThreeSignerVisit.py) runs two full honest signatures at a common p with no stubs. Keygen makes 381,545 tree calls plus 3. On sign, 2,254 of the 2,257 verifier requests match, and the last 3 come from keygen.

It depends on Selection, the upper and lower inputs, the signer slots and the ring trace. Still open:
- that a verifier win matches an issued opening;
- independence of unused answers;
- the physical price and expected cost;
- that every signing attempt succeeds.

**Signer visit refereed and revised.** An independent reader found that the note discharges the lower inputs §4 entry assumptions on paper, for an actual issue; before it they were only restated. It also found the §6 prefix induction sound. A second read checked every Lean lemma the note cites on main: each exists and states what the note uses it for. The fuel premise is settled: keygen and sign share one CYCLE_LIMIT = 2^36, metered per instruction. The revision answers the remaining points:
- the sign image is identical at the pins;
- layout 32/80;
- the actual selected state returns to 1010, and s.setPC 1018;
- the paper values in the `Fields.Outside` holes;
- reload via `Advanced` and `Live.markedSkip`/`markedNext`;
- §4.3 uses `to_menu_storage` (MenuReady at 6d8c, the clear store at 6d98);
- new checks of the post-leaf x3 instructions and the x31 reads.

New §6.3 (with ring trace §3.5) shows that, for fixed sk, h and p with some successful owner invocation, the good packet is the same over all answered prefixes, even when it occurs many times. Still open: releases only at the actual entry; no discount for repeated physical calls; unexamined hits and inter-table agreement.

**Using completeness to identify the signing log (refereed).** The new [issue log](Uniform2754WorkerThreeIssueLog.md) note puts the all-message premise into the fixed loss. Machine X is literally `!(eval H (s.everyMessageSucceeds sk))` on the same submission. Both laws are written on the same covering oracle D (`HonestOracleEager`, `FinalGame21.eager`), with no interleaving. The security implication takes completeness separately; it is obtained before `certificate_of_paths` by repeating its derivation on the same evidence. Deleting tables that fail all-message success costs 2^-128 once. It replaces the tree deletion, and the whole fixed loss F = 16/2^132 (or 17/2^132) sits outside β, via `mixed_horizon_fixed`; an independent reader confirmed the room is 2^-126 for the whole slot. Every remaining issue is then identified at the first present opening, at walk length 2^25 or 2^26, with a floor of 380,724 actual calls.

Open premises (§6.2):
- the installed distribution, and the joint laws of the chosen failure sets;
- compatibility on retained tables;
- identification of the public key and the menu;
- history agreement, or its charge;
- (7) on the kept table, and descent premises 1–4.

It certifies no positive cell or win bound.

**Selected packet across all visits, and the completeness route, refereed.** An independent reader confirmed that signer visit §6.3 and ring trace §3.5 close the step from one invocation to all visits on paper, for any p with a successful owner invocation. Over every examined offer at p, the good packet set is {q_n}, and the count of good occurrences is kept separate. The packet encodes p, so packets at different addresses cannot collide. A revision adds that a repeat visit at the same p within one sign starts fresh: lower inputs §§2–4 overwrite live rows, clear the active flags and reset the refusal counter, and Selection §2 resets the budget, frames and lists before Seek. So an owner miss cannot be followed by a success at p on the same table. Two cases stay open: a good offer at a p with no successful return, which needs its own price or a no-release argument, and a public query that hits q_n before any release, which is the guessing event some price must pay.

The same reader verified the issue log against the Lean: the common covering oracle law, the literal X, the F slot through `mixed_horizon_fixed`, and completeness rebuilt before `certificate_of_paths`. Caveats:
- `Runs` counts compression blocks, not calls, so the 380,724-call floor rests on the paper itemization.
- `eager`, `winChance` and the trial-step cases sit behind a module whose closure reaches excluded tables, so the public build does not check them.
- The X continuation and the security signature change are not in Lean yet.

**From installed tables to kept wins at a fixed owner mask (unrefereed).** [Status](Uniform2754WorkerThreeStatus.md) builds the `Strong2754P.Comparison` input on paper. Tables are grouped by the exact owner Success mask fixed before r and Y are drawn, and the conditional menu is uniform on the nonempty mask class, independently of r and Y. On that class, valid and installed observed equals kept with no density loss, and `exact_billing` plus a per-menu reader bound give reward at most price plus a residual. Still open:
- the seven `Laws` estimates;
- the aggregate residual bound (16);
- compatibility (8), or a price for its failures;
- consistency of the public responses, the release and read issues, the upper-verifier descent, and the unexamined lower calls.

**Grants that see the current opening (unrefereed).** [Lookup](Uniform2754WorkerThreeLookup.md) addresses the OpeningGrant §6.4 gap, where the choice and the grant did not receive the current opening. At each usable key of Status, the route and the local grants may depend on the exact current opening and on all earlier processed lookups, absent signatures included. Only for `Meter.posted_pay`, a reader-side translation records the ticket and option in each issue (44 extra bytes) and erases them pathwise. The machine and the public signature are unchanged, and the same Comparison and residual apply. Still open:
- the rules fixed at k (§2.1);
- the fallback must return actual replies;
- issued signatures must agree byte for byte, which needs a compatible mask and the selected signing data;
- unframed outside replies;
- the verifier descent and the gap bounds.

**Replay law for the local service (unrefereed).** [Replay law](Uniform2754WorkerThreeReplayLaw.md) targets the unframed outside replies that Lookup leaves open. At active places it partitions the successful block by `historyEvent`. Conditional on the class, it draws the selected labels by `Probe.weight` and one independent full word per distinct symbolic first read. The rest of the table stays uniform, and the exact slots are recovered for every completion. §6 replaces every first public read with a fresh tape word, and the inverse rebuilds the tape left to right, so the table stays uniform on S. The note checks this on an exhaustive six-cell scratch model (442,368 table/tape pairs inverted). Still open:
- a service that meets the no-access and causality assumptions;
- a price for the hidden-input test;
- agreement with the real machine's replies.

**Local reads priced by the reader (unrefereed).** [Local read](Uniform2754WorkerThreeLocalRead.md) builds the local service from released labels only, on top of Replay law. At active packed places on a clear run, every first read agrees with the moved oracle, except selected quarter inputs that are missing a child. A direct `Action.step` on the same history pays the middle input hits. Fresh tape at unexamined packets pays the ring targets, the nonce included, and both lifts of the truncated owner-root target through a mark plus the unused unit fee. There is no extra rate. §7 takes the reader mean on usable keys as the pay, with zero gap, so signed credit carries across keys. Still open:
- the quarter input event (C still contains each quarter input fee);
- matching the physical owner reference;
- actual issue payloads;
- secret-address queries;
- the upper descent;
- the combined inequality (5).

**Variable reader fees (unrefereed).** [Reader fees](Uniform2754WorkerThreeReaderFees.md) generalizes `Meter.posted_pay` on paper. At any pre-step snapshot of an unframed request, a deterministic fee g and a test on the current tape word with uniform incidence h satisfy g ≤ f = 2^-128 and g + h ≤ `Menu.c`. Sign and framed digest steps have zero fee and no test. The same posted estimate follows by the weighted endpoint identity and path induction. The note covers f + μ135 at row 45, degree 34 and 2μ131 + 0 on owner roots, with eight rate rows checked exactly. Still open: pricing the input events (a separate estimate), and output tests on the actual service word.

**Rebase of owner selection to a zero row-two bank (unrefereed).** [Rebase](Uniform2754WorkerThreeRebase.md) shows that owner selection survives a change of the row-two bank. `changeBase` from a zero lower exterior works with the actual `Law.Success` under a constant request (§2). Higher data are built without sk, including delayed coefficient placement (§3). The physical owner prefix R_p at a zero row-two bank gives compatibility and the joint product (3) (§4; its bound is open). On auxiliary classes, a check on a representative suffices for the actual selection, including x changes and every free completion (§5). Still open:
- release and verifier pricing;
- the price of an unexamined good draw;
- the auxiliary checks;
- numbers and Lean.

**Repeat risk at a dirty owner launch (unrefereed).** [Nonce risk](Uniform2754WorkerThreeNonceRisk.md) gives a direct price for dirty successful owner blocks, without multiplying across places. Every installed coordinate is frozen except the genuine quarter nonce answers at p. Outside one event of probability below 2^-1500, which is independent of those answers, the conditional chance of any repeat of a retained label within a site and degree in the full physical tip lists is at most 81,920, 77,824 and 119,808 times f at widths 16, 32 and 64. The bound uses a preimage moment along 15 maps and bounded differences on capped off-diagonal sums. There are at most 26 opportunities per sign, and 26 × 119,808 = 3,115,008 is below the floor of 3,217,187 calls on issuing signs. Still open: counting first launches before a genuine nonce request, and moving that payment into the priced service.

**Physical owner menus without an auxiliary comparison (unrefereed).** [Physical menu](Uniform2754WorkerThreePhysicalMenu.md) works from the actual status. Block B_p includes all joins and HT0 draws, and it is independent given the higher data. A place is active when it has the physical one and no examined label repeats. On active places there is a conditional product for the 46 selected labels per owner, with independent full words elsewhere off the examined cells. Inactive places keep everything except the nongenuine quarter pairs. The middle one-test fee is paid directly, and the descent goes down to the genuine row-two inputs. Still open:
- the quarter input bound;
- the sign cost at inactive places;
- the upper words and the deeper rows;
- why the verifier lands on an active place.

**Deep and quarter inputs on the same reader (unrefereed).** [Deep read](Uniform2754WorkerThreeDeepRead.md) defers both seed placements. U is independent by deep location, with one free-cell move. Its (2) pays the first missing deep or quarter input, at inactive places too and for either seed. An active issue with the higher cuts gives all 180 fields, also on the prefix before later failures, given pk and the token. At an active verification with the same HT0 word and carry, the tests not named give the lower event and the signed lower fields. Still open:
- the price of reaching an inactive issuing place;
- the upper identification and descent;
- guaranteeing an active verification;
- the mask moment bounds and the law inputs;
- the final total.

**Price of the first inactive issue (unrefereed).** [Launch price](Uniform2754WorkerThreeLaunchPrice.md) takes the first inactive issuing place on kept usable wins. It projects the witnesses off V_p and keeps the prefix up to the first marker. Every usable extension either reaches 26 × 119,808 silent ordinary steps before that sign, or loses that p to one distinct earlier middle-input hit. The fee factor 1 + 2^-60 covers the loss, and the same q leaves 102,178 calls spare per issuing sign. Under the laws, the extra fixed loss after bias is below 2^-225. The bound is f·E[D] + Cf·E[M] + δ. It depends on the mask laws, the other prices, the completeness and machine hypotheses, and the bound on R. Still open: non-issue at the verification place.

**Linked reads in the reader's price (unrefereed).** [Reader links](Uniform2754WorkerThreeReaderLinks.md) adds a counter l to the reader's reward, with reserve b_n − t_n(1−c)^l. Within the same posted price it pays for the ordered double-leaf tests at 4m and the three-stage final key tests at 5f + 6f². Reverse orders cost at most 5q f² combined, and a prescribed intermediate coincidence on free inputs costs at most q f². Together that is at most 6q·2^-256. It needs one free-cell move and the actual examined calls. The script checks both endpoint inequalities, all two-symbol orders and the links at two and three stages, 96 + 11,520 cases. Still open:
- that the free and prescribed parts have the required law;
- access to prescribed inputs before release.

**Late projection refereed, evening of 26 December.** A referee found no error in the [late projection](Uniform2754WorkerThreeLateProjection.md). Its §§1–2 and the final ceiling match `sharedCharge`, `packedReceipt`, `packedCost`, `leafFactor`, `Shared` and the 447 tariff keys on main. §3 (plan construction) and `Shared.census_sum` are with the referee now. The note's new `--export` writes the 50 integer plans and 447 prices (sum 89,133,172) for the Lean generators. To use 89,133,172 in Lean still needs a projection theorem over those rows: `weightedLateAt` fixes P at 89,609,654 through `DpSharedRows`, whose 25 generated files were regenerated and match the public manifest. A second reading found no gap in `PolyProof` (`Quad.sound`, `reserve`, `capped`), in the backward induction of `grid_bound`, or in `Shared.census_sum`; §3 matches `Recipe`, `Frame`, `Poly`, `Suffix` and `Initial`. `shapeCount h m` is `digit (lookup h) m`, with `lookup_ok : packed h (-1) 0 31 = lookup h`, which is in an excluded module. The `Exact.Weighted` `terminal_bound` that `grid_finish` needs is generated by the public `generators/Uniform2754LateExactPrefix.py`, and all 124 hashes pass. The remaining closure work is build-only. A second checker, [LateCheck](scripts/Uniform2754WorkerThreeLateCheck.py), independently re-derives the exported plans. It covers the backward join (2^112), the polynomial coefficients against the packed digits (2^96), `Wgt`, `Frame.full`, the binomial mixing and `packedReceipt`. All 1,762 steps, 36,984 cells and 447 ceilings match the 89,133,172 total, and it rejects 894 altered tariff records and 100 altered suffixes. DirectFees gives 723,609,753 under two premises.

**Lower descent: referee gaps closed, evening of 26 December.** A referee checked the revised [lower descent](Uniform2754WorkerThreeLowerDescent.md).
- **GAP A** is closed on the counted path. E ≤ N is now proved from `paid`, `terminal` and `under_exact`; Q ≥ 3 is derived, and the service charge is cost × (Q − 2) on the source table U.
- **GAP B** is closed on paper. The addresses-only `owning` is the same proof with `hit`, and its Lean twin is with a writer.

The referee also found that the panel can never absorb §4.1's quarter-pair output test. The new §4.1.1 makes this explicit: conditional on the fallback matching on the fibre, E[output test · (1 − mark)] ≥ 1 − m, so the explicit fallback test is left unpaid.

Still open: the output test F, the keygen and signing lower bounds (`floor`, `low`), the opening-core labels, and the fallback and signing premises on the physical path.

**Signer slots revision and interior rows matched, evening of 26 December.** The revised [signer slots](Uniform2754WorkerThreeSignerSlots.md) adds:
- the full invariant of the divide routine;
- the decoder interval relocation table;
- the packing invariant;
- an `--export` check of the generator's output (all 18 divide and 283 decoder words reassembled, 3,108 divide probes, 2,025 synthetic decodes, the caller test at 74a4 through each HALT).

`pathRadix` is bounded for all m ≥ 1. Still open: the physical release proof, locating the entry in the actual log, and the search, release and agreement obligations.

The six further interior rows replayed by the independent reader, (16,4), (64,4), (32,12), (32,20), (16,28) and (64,28), match the author's saved row logs in ceiling and digest. One full width is being replayed for a per-width total.

**Trial mean refereed and revised, evening of 26 December.** A referee checked by hand:
- the reuse of the 70 old cells (the old bank contains no K-dependent values);
- the three-term minimum;
- every row margin and every P value;
- the subtotal ceilings.

The revised [note](Uniform2754WorkerThreeTrialMean.md) states the margins row by row (minimum 23 in case 13). It also names which repair bound and high tail each case uses:
- Rw/168 for cases 14, 18E, 16W, 24A and Raw;
- Rp/92 for case 13;
- Rp/168 for case 16E.

Rp, the paid terminal with the late projection, is conditional on FourReceipt's terminal hypotheses. §5.1 removes that dependence if the late projection bound is available: with it, cases 13 and 16E fit after adding 8 to L and M (margins ≥ 15 and ≥ 88). Case 16E also fits the wider bound with the 92 tail (margin 135). The 1150 ceiling relaxes the cited 1,089.996.

A further revision states what each fallback rests on. Rp needs the paid rows, the paper terminal rows for loads 6–28, and the repaired `Current`. Ra and Rw need the two separate unproved bookings, warm 951.624 and terminal 117.578906, together with the repaired `Current` and the late projection. That projection is 1,139,739,434/2^20 = 665,816,948 + 89,133,172 + 384,789,314 ticks. The referee found no error in it, but it rests on two unrefereed paper proofs (direct and projected) and on `weightedIncompleteClosed`, which does not yet build from a fresh clone of main. A referee confirmed the paid substitution (1,382,519,568; F = 1,064.010591209), and the Walk stage transcript gives 16,806 for loads 3–5. Case 13's ceilings are L ≤ 21,309 and M ≤ 40,326, with +1 and +4 keeping M − L = 19,020 so that P = 186 is reused.

**Ring trace revision, evening of 26 December.** The revised [ring trace](Uniform2754WorkerThreeRingTrace.md) adds:
- the memory layout;
- explicit bit slices for G1 (j < 46, i < 2049, e ≤ 34);
- G3 recovering ⌊i/2⌋ rather than parity, and G4 recovering p and the ordered children;
- message low byte 3;
- the no-RET proof via `symRun_reloc` before and after;
- the address and PC maps.

A new image checker, [RingImage](scripts/Uniform2754WorkerThreeRingImage.py), covers:
- all 231 ring words and both merges;
- 255 synthetic starts through PC 8280;
- 144 owner cases;
- 23 guard values;
- 140,313 ordered requests.

Still open:
- that these states are reached from a valid signature;
- the remaining §3.3 implications;
- release;
- the signing and payment laws.

A referee read §3.3 against Selection, UpperInputs and SignerSlots. Together they supply only the examined half of the local implication, and only for one fixed successful invocation or an exact replay of it. Still owed:
- unexamined origins, which need the probability argument; no budget is charged yet;
- draw equality between the verifier's (l, r′) and the signer's selected pair;
- release;
- ticket invariance of the owner search at l = 0;
- care with the mutual deferral between SignerSlots §1 and Selection §1.

"Reached from a valid signature" rests on Accepted bytes §§2–3, not on the synthetic script checks. §3.3 stops at the ring endpoints, so agreement of the 46 ring marks is separate.

**Quiet survivor link proved, evening of 26 December.** `quietSurvivorLink k : QuietSurvivorLink k` is now a theorem with no hypotheses (`Uniform2752QuietAssemble`). With it, `quietHistoryCard_eleven_proved` gives the history-card bound `S.card ≤ 39/40 · (width k − 1) · 2^44` for every `QuietHistory k z 11 S`, with standard axioms, built clean in the full tree. The chain is the `Uniform2752Quiet*` files:
- the dark-survival DP (`ndp_survivors_le_max`);
- the start counts (`QuietStart`, `cntSil_start`);
- the count recursion (`cntSil_succ`, `cntSil_ndp`, `sum_cntSil_le`);
- the site and event bridge (`QuietSite`);
- the injection (`inject_le`);
- the reading of the `.dark` blocks as silence at each of the 44 steps.

An independent vacuity audit of the chain found no vacuous statement. This removes `QuietSurvivorLink` as a premise of the history-card bound. A second independent audit read the instantiation of `quietSurvivorLink`. It uses `QuietHistory` and `Models` exactly as defined, with no clause weakened; `.dark` at block 4·b′ gives silence at each step through `atSlot` and `slot`. `quietHistoryCard_eleven_proved` is the HCV2 bound with only `hlink` discharged. `coupledPairCard_eleven` still takes `hlink`, and its proved variant is with the writer.

**Ring and owner descent consolidated.** The ring trace's new [§3.4](Uniform2754WorkerThreeRingTrace.md#34-one-owner-history-at-a-fixed-place) proves on paper, from signer data alone, that the last owner offer is the only one accepted. It also proves that this offer is the same on every successful visit at a fixed p, which gives owner first-good, the carry and owner replay at p together. Selection and SignerSlots now order their premises per invocation, so they no longer defer to each other. Still conditional:
- agreement on examined packets, and the exclusion of unexamined or other-packet hits;
- the real-log entry, ticket and delivery for release;
- the lower descent hypotheses;
- the same message and salt, and the SignerSlots §7 fields;
- global log and replay conditions;
- descent above HT0;
- prices for exceptional uses.

No probability is booked, and the search and visit induction is not in Lean.

**Accepted bytes premises supplied.** An independent reader found that five premises of the ring trace's memory table were assumed rather than derived. [Accepted bytes](Uniform2754WorkerThreeBytes.md) now derives all five on paper:
- the actual store order of p, d and lf0..lf3, with token and profile at 4384/4392;
- an interval for every verifier write up to PC 6496;
- owner-first moduli from pathRow and use by cursor;
- D45 ≤ 13 from validGuard, and the nibble order;
- all 17,520 earlier source objects unchanged between the pins.

The new [ReadFrames](scripts/Uniform2754WorkerThreeReadFrames.py) check runs the assembled prefix from verifier entry through the first draw, on the published verifier export. Still open: matching an actual issued trace, and any success condition for the rest of the verifier.

**Selection revision and referee items closed, evening of 26 December.** The revised [selection](Uniform2754WorkerThreeSelection.md) answers both items the referee left open.
- **STOP order:** at a successful nonroot join, every final site call is appended before any STOP, discarded entries included. A second-pass hit skips the HASH; a miss advances END before use. STOP is read after the pointer write and the USED update on both paths (HT3 PCs 5d60–5d78).
- **Owner tips:** each completed entry emits exactly one tag-1280 `Root.packet` HASH (at 6fbc), even after two hits. Chain calls are a separate kind.

This removes the abstract menu premise for the concrete code, under the cache invariant of LowerInputs §3.2. The image checker covers all 11,946 first-walk occurrences, 112 owner roots among them.

Still open:
- requests never made, which need the separate probability argument;
- the same correspondence for any replacement menu;
- identifying the result with the screened judge of UpperCuts §5.

A second reading decoded by hand the six-word block before the root HASH and the chain routine, from the instruction words. The block is load-only, with no ECALL. The routine has exactly two HASH sites, 3104 and 3168. Every chain header has low byte 231, set by the menu's miss path before every chain call, so it is distinct from the root's tag-1280 header. A follow-up revision pins the signing ports (8192/64/8256, x5 = 0), the miss stores at 6e3c/6e40, the six loads at 6f80–6f94 and the sole root call at 6fbc. It adds image checks of these words; each of the 112 cold owner entries makes 1 root, 6 pair and 42 unary calls.

**Upper trace and verifier price, referee points answered, evening of 26 December.** The revised notes now cover:
- the draw and check code slices;
- the actual `InputWords` and `Loaded`, via `DrawArithmetic.run` from a state shifted past the three row loads;
- the quotient cutoff kept distinct from the rank remainder (`Nat.mod_lt`);
- the inlined 19 coverage words to PC 8904 (115 instructions, 142 ordinary cycles);
- `x11` at the last nine digits, `expandSibling` writing nothing, and the `x24` mask and six endpoint loads;
- `Stage.varying` for all three fields, and the rejection inequality stated explicitly.

The image checker now checks every SYSTEM word from the draw through coverage (4, three of them rejection HALTs), all 1,746 coverage digit tests, the four counts, the six loads and the 15 top words. The totals are unchanged: 204,005 ordinary cycles, 2,257 blocks and 497,415 cycles. Still owed in Lean: the draw glue into `SplitDecoder.fromDraw`, the inline coverage twin of `CoverageRun.run`, and the segment witnesses. Both Lean items are with a writer.

**Trial mean on fourteen cells, evening of 26 December.** [Trial mean](Uniform2754WorkerThreeTrialMean.md): at K = 5713, only width 16, loads 11 to 24, need new ordinary estimates. The other 70 cells reuse the kernel-checked literal cell costs, via `fullTable`, `selectedPlan`, `firstCellRate` and `meanok_pointwise`. The bounds are E ≤ 7,673 and M₀ ≤ 22,924, plus scaled repair ≤ 9,712 and high ≤ 1,090. These give L ≤ 21,190, M ≤ 40,210 and P ≤ 186, with every row margin at least 35 at the same funded constants (`funded2754Off`, `validAtOff_point2752_36`). Loads 12 to 24 suffice with paid repair ≤ 9,623 and high ≤ 982. This removes the 84 separate ordinary-mean premises from the mixed result. Conditional paper: the grid comparisons on those cells, the common physical receipt, and the payment, law and bridge premises remain inputs. Arithmetic reproduced by the note's script.

**Lower descent and opening grant revisions, evening of 26 December.** The notes now answer both referee gaps. On GAP A, an explicit bound E ≤ N, on a counted win with returned key (floor 3, low 1, same compiled tree, paid), gives E ≤ Q − 3 < N = Q − 2, verification included. §1.3 transfers it by prefix induction, and shorter tapes get a separate late first-use event, since fallback agreement alone is not enough. On GAP B, §3.2 gives a direct proof from the address witness, so `owning` is no longer applied to a nonce. The opening grant now cites `Paths.cap`, `GuardWord`, `accessible` and `released`, separates the sibling base from the leaf base, and states the `CoreInv` distinction. Still open from the Selection read: the order of the STOP test and the request in §4.2, and the owner-tip premise of §6 (one final root request per completed entry).

**Verifier price revision, evening of 26 December.** [Verifier price](Uniform2754WorkerThreeVerifierPrice.md) §6.2 now supplies paper witnesses for `VerifyStages.Obligations` on arbitrary input at the original limit 204,005. Each layer gets two new cuts: before the final chain HASH at PC 10672 using `Covers(pairs+2)`, then at 10772 for singles and 10912 for doubles. The stage bounds are V, L and r+1, with 256 saved at unpack and the joint profile used. The total is 91,165 (digest) + 112,811 (max tail) = 203,976 ≤ 204,005. The note links `candidate_limits` and `worst_case_2257`. The §4.2 count is reconciled with Lean: one query per folded step, 23 ordinary cycles (`FoldRound` fee 2 + 21, fee 2 by `Half.enter`). Both group to 1 + 23z ordinary cycles and z calls, after 42 setup cycles. Still owed: the segment witnesses in Lean, a checked execution of the verifier image, a Lean `Caller` instance for the image, and the proof that a parsed issued signature exits successfully.

**Adjusted payment in Lean, evening of 26 December.** The modules `Uniform2752AdjustedFee`, `Linearity`, `ComparisonP`, `ComparisonRetryP` and `LossRows` are on main. They give the fee of the T4 Adjusted note and prove it is one at a kept win (`feeOn_eq_one`, `adjustedRetained`). They also give the linearity step (`remaining_adjusted`, `actualSide_adjusted`) and a comparison theorem, `comparison_of_recordsP_retry`, that avoids the incompatible `EnvironmentP.retry`. All five build cleanly in the full tree with standard axioms. These are conditional results. Callers still owe the per-k bound `share : eventMeanP ≤ retryShare Q (b k)`, which is the real open step, along with the stand-ins `valid`, `pay`, `event` and `env.rawLaw`/`cover`.

**Interior receipt reproduced and second read resolved, evening of 26 December.** The author reran the existing public receipt in full, unpartitioned, on Python 3.14. It matched the Python 3.11 partitioned run exactly on all 75 sorted row records, every row digest included: 2,132,570,680 ticks, rows digest `7a6f13ef3f7824ffe7e6f628f1645623156b0cbb7c25f0bdc6020191d04d9c83`, 19,935 s, peak 1.23 GB. The independent reader's branch-1 gap of 6.3 × 10⁻⁴ turned out to be the reader's own misreading: transport takes the lag 14 to 19 maxima over all forms, not over reachable residues. Once corrected, the reader's own code matches branch 1 to the tick at row width 16, load 20 (170,315,830.895, ceiling 170,315,831). It also reproduces K at loads 4 to 28 from `Wave.verify` and `Cyclic.good`, and finds no error in the §4 deductions. The reader's exact-rational recheck of seven rows is running.

**T4 lower descent, evening of 26 December.** [Lower descent](Uniform2754WorkerThreeLowerDescent.md): suppose the HT0 draw is the selected owner packet, with a successful owner reference, a common processed prefix and service path, and the actual core, menu and release inputs. Then either a stated first-read output event, an unavailable-input event or a tape-mark event occurs, or all owner quotients, the 47 lower fields and the nonce are genuine and `Scan2754P.event point2752 b.sd g` holds. The coupling fixes even unexamined quarter pairs and owner roots, so `alive` alone cannot price their outputs. The note gives the remaining first-read tests explicitly, including the seed and guard cuts at 34 and 35. Still owed: the upper descent into its §2, agreement of the service path with the actual issued bytes and reads, the release and menu inputs, and probability bounds for the input tests at the observed prefix and for the remaining events. Paper, unrefereed.

**Opening grant refereed (read only), evening of 26 December.** A referee confirmed the closure equivalence to `Scan2754P.event` exactly, including the index offsets, the row-0 waiver and all three guard tests. The reverse first-present signed list is correct for the eager core (`esignLookup`), but its hard direction is not in Lean; the nearest statement is `CoreInv.hsd`. The §3 row caps are load-bearing and already in Lean, as `Paths.cap`, `Paths.bounded` and `GuardWord`, but uncited.

**Existing Lean for the T4 owed items (read only), evening of 26 December.** A referee searched main for declarations that already state owed items of the T4 notes but are not cited by them. The list is in [T4ExistingLean](T4ExistingLean.md). The strongest finds are the signer routines for SignerSlots (`SaveTop.run`, `HT3.to_ht2`, `SignOpening.run`, `SignPackCall.call`, `PackTail`); `VerifyStages.candidate_limits` and `Draft.worst_case_2257` for VerifierPrice, given its Obligations hypothesis; `Pk.pkRootOf_nat` for UpperTrace (5); the length-split lemmas `Compiler.within` and `replay_length` for Machine (4); and, for Trial line 2, the kernel-checked mean table (`fullTable`, `meanLiteral`, `mean_point2752`), which leaves only a numeric bound on `tableCost repairRate`. Caution: `KeyFloor.three`, `split_all` and `adaptive` are stated for the 2,755-byte `candidate`, not 2,752. Unresolved: VerifierPrice's 23 queries per step against `FoldRound`'s fee + 21 per round.

**T4 processed openings and the helper event, evening of 26 December.** [Opening grant](Uniform2754WorkerThreeOpeningGrant.md): at Π = point2752 the signed prefix list is exactly the reverse first-present list of distinct issued messages (payload none included); `Scan2754P.event` holds iff the 47 requested marks lie in the least primitive, unary and join closure, waiving only zero-cut row 0; projecting to the owner rows gives a local Forward grant at the post-lookup deadline under fixed O or online state. The constant current-option substitution of §6.3 covers only those payload fields under selected-table agreement, not history reads. Still owed: provenance of the tested marks at the right deadlines, exact agreement with the physical core and replies, the signed-point comparison, and the interface and service input proofs. Paper, unrefereed; the structural checks are reproduced by the note's script.

**T4 lower marks and repeated visits, evening of 26 December.** [Lower inputs](Uniform2754WorkerThreeLowerInputs.md): at fixed p, key, h and the stated live setup, the owner selector and every examined menu repeat, so HT0's D is fixed regardless of route, owner or cuts (this closes the owner-stability step left open in the upper inputs); the 47 lower marks plus the nonce open the exact owner root, the forward endpoints are ordered, and the menu calls follow an exact prefix count. Still owed: identifying a submitted opening by descent needs first-use conditions, and agreement with the full auxiliary reader (`Wire.owner`) needs within-site and degree injectivity. An independent reader found that this assumption is exactly the existing predicate `Opening.sound`/`valid`, that its consequence is already proved (`restoreOwner`, `agreedRoot`), and that it is already priced (`applies` with `exception_loss`, `clash_bound` for degrees 1 to 7, `injective_of_clean` for degree 0), under the uniform law of the auxiliary reader rather than a conditioned prefix. Paper, unrefereed; local runs reproduced by the note's script.

**Signer slots, selection and upper inputs refereed (read only), evening of 26 December.** An independent reader checked [Signer slots](Uniform2754WorkerThreeSignerSlots.md), [Selection](Uniform2754WorkerThreeSelection.md) and [Upper inputs](Uniform2754WorkerThreeUpperInputs.md) against main: no constant contradicts main; only loose line ranges and two wording points. The path-radix bound q(m, y) < 2^104·pathRadix(m) < 2^128 was settled by hand for every m ≥ 1 (the same argument as `path_roundtrip`). Not checked by the reader: absolute PCs (they need an assembler), the bit-level semantics of the legacy divide and decode slices, the aliased loop internals, that the HT3 call and the saved copy spare the count banks, and the replay and induction arguments beyond reading.

**T4 upper leaves and screened offers, evening of 26 December.** [Upper inputs](Uniform2754WorkerThreeUpperInputs.md): from the actual signer, given successful inputs and the stated frames, the HT leaf triples and marks (including the HT3 tail), the field and draw arithmetic, the generated judge and the emitted D match the Lean definitions, and choices and matches are identical at a fixed packed suffix with fixed tables, so successful HT1–HT3 D at the same upper address repeat. Still owed: HT0's D needs owner stability at fixed p (a separate owner and ring argument), and the upper-cuts handling of unexamined requests, endpoint agreement and input release. Paper, unrefereed; local runs reproduced by the note's script.

**Machine transfer and trial refereed (read only), evening of 26 December.** An independent reader checked [Machine transfer](Uniform2754WorkerThreeMachine.md) and [Trial](Uniform2754WorkerThreeTrial.md) against main: no constant contradicts main; the machine note has four location slips and one existing lemma it should cite (`tfixed_tprefix`). Paper only in the machine note: the general-test trial and its assembly, the disintegration step, the call-list equation and its length, the interpreter-trace induction, the root identification off the lost event, the length split with J ≤ 2^40 (Lean has only ≤ Q − 3), and one coin bound over all keys. Paper only in the trial note: the `high` hypothesis, the cell obligations and their bounds (present only in scripts and generators), and the merge argument; the sample layer hard-codes 2^26 throughout (the root layer is generic, with an untested 2^25 instance), and there is no combined 2^−272 lemma at 2^25. Part of the trial's row argument is redundant with kernel-checked rows already on main.

**T4 selection in the sign image, evening of 26 December.** [Selection](Uniform2754WorkerThreeSelection.md): on each successful tree return, given live triples, the owner menu and the offer interface and frames, each site's selected value has exactly one source among all examined entries at that site (both passes and earlier discarded entries included), reuse matches both pointers, and the root pair is the first one the callback accepted on the whole history. For a double tip this identifies the second request, nonce and first answer; a different first request with the same answer still needs its own event. Still owed: requests never made (a probability argument), a Lean proof, a search success probability, a signer cost bound, and matching against the screened judge of the upper cuts. Paper, unrefereed; local runs reproduced by the note's script.

**T4 signer slots and packing, evening of 26 December.** [Signer slots](Uniform2754WorkerThreeSignerSlots.md): given the selected subtrees, live pointers, marks, digits, paid scan and frames, the saved top fixes the packet mark, the descent writes all 41 reversed sibling fields into the verifier's slots, and a successful pack writes exactly `Wire.pack` (success itself forces zero unused words of partial fields; `Stores.Keeps` alone would miss the saved heap and both quotients). Still owed: the frame and preservation proofs for the other routines, that the data were actually produced, matching search records to their releases in the log, and the agreement assumptions. Paper, unrefereed; arithmetic reproduced by the note's script on synthetic inputs.

**Upper trace and verifier cost refereed (read only), evening of 26 December.** An independent reader checked [Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md) and [Verifier cost](Uniform2754WorkerThreeVerifierPrice.md) against main without running the scripts: no content mismatch, only range drift. Steps without a backing definition: in the upper trace, the three-bit shift (it needs the high bits of x24 to be zero), the six endpoint loads, the cursor reaching 0x5480, the ρ computation in a legacy block, and exactness on HT0/HT2, which silently needs e = 0 (e = 1 is covered only as a bound); in the verifier cost, the merge's 30 cycles and the owner root's 42, the ring per-iteration counts (legacy code), the folded-column constant 42, the cut 512, and the reuse of success-trace inductions under failure-agnostic invariants. Not checked by the reader: the sums of L_i and two M-op counts in legacy slices.

**Ring trace refereed (read only), evening of 26 December.** An independent reader checked [Ring trace](Uniform2754WorkerThreeRingTrace.md) against main: the content of every cited range matches. Steps not backed by Lean on main: `Ring.unique` covers only row < 2, site < 256, degree < 8, so its extension to j < 46, i < 2,049 and e ≤ 34, the injectivity of (3) and (4) and the cross-class distinctness are paper; the inline merge has no lemma (the existing step lemmas assume the full 29-word code with its return); the legacy-word behaviour at the old PCs is checked only by the script; and the memory contents the code loads rest on the unproved machine reads.

**T4 verifier cost on arbitrary input, evening of 26 December.** [Verifier cost](Uniform2754WorkerThreeVerifierPrice.md): on any input and any hash answers, rejects included, the 2,752-byte verifier finishes within 204,005 ordinary cycles and 2,257 blocks, 497,415 cycles with the block charge, leaving 52,985 cycles of room and no unfinished runs. Still owed: a Lean proof of the run, and that a parsed issued signature makes the verifier exit successfully (the covered predicate of `Verifier.Paths`), plus actual issuance. Paper, unrefereed; arithmetic reproduced by the note's script. The author also confirmed, from the signer generator, that the two modulus-1 slots are the first climb slots of HT1 and HT3 in both verifier and signer order, which answers the question raised in the byte-binding read.

**Byte binding refereed (read only), evening of 26 December.** An independent reader checked [Byte binding](Uniform2754WorkerThreeBytes.md) against main: every cited range matches. Steps not backed by any Lean on main: the machine reads behind `descRead` (inspection only); the converse slot inverse pathQuotient m (recover m Q x) = Q; the leaf and top recoveries (4) and (5); the decoder relation for `mark` (a hypothesis); in the binding step, injectivity of `toNat` on 2,752-byte strings, the same-profile premise and injectivity of `fields`; and a map from Place to profile. The author's revision closes the last two on paper: the same message answer gives the same packet and profile, and byte equality follows from `pack_toNat` and `BitVec.eq_of_toNat_eq` (no injectivity of `fields` is needed); the profile function is now explicit. The modulus-1 placement is intended and matches the signer order. The machine reads, the converse slot inverse and the leaf and top recoveries remain paper only, and the `mark` relation stays a hypothesis.

**T4 upper verifier trace, evening of 26 December.** [Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md): after the accepted bytes and the ring and owner trace, a successful verifier exit makes exactly 2,257 one-block hash requests in a fixed order through HALT (the draw arithmetic, the split decoder, the wide rows before the inlined return, all column packets of the upper cuts, the nonce in both leaf calls, the ordered children and side, the exact `Pk.merge` and two repeats), ending with pk = pkSumOf p* + 5·(z mod M). Still owed: identifying the actual requests with designated signing replies (or charging those events), including the three-call key comparison and the double leaves, plus selection, output, release and the link to the signing history. Paper, unrefereed; no Lean claim; checked against the corrected checker model (e = 34) on 591 synthetic inputs, all 1,319,105 requests and outcomes matching.

**Adjusted payment refereed (read only), evening of 26 December.** An independent reader checked [Adjusted payment](Uniform2754WorkerThreeAdjusted.md) against the Lean on main. The proposed fee satisfies `fee`, `nn` and `compare` of `Retained`; `valid` is not satisfied by any fee and remains (it is load-bearing: the positive branch of `keptRecord` uses it). Trimmed rows carry no fee into `Family.actual`, only −excess. The existing `comparison_of_recordsP` cannot be reused with this fee, because `EnvironmentP.retry` bounds the untrimmed fee mean, which this fee makes false; an edited `comparison_of_recordsP` is needed. Still to prove: the linearity step C_k = R_k − E 1[L = P = 1], `valid`, a genuine bound on R_k (both offered routes are assumptions at present) and the §5 physical rows. A follow-up read settled the one step left open: `freeze` makes "L = 1 iff some row guessed" (note lines 45-47) correct verbatim, and P = 0 iff the tag is off and alive = 1; the §5 citations of `clean` and `Certified` match, with line drift.

**T4 upper cuts, evening of 26 December.** [Upper cuts](Uniform2754WorkerThreeUpperCuts.md): given the ordered last triples, the actual schedules, one selected screened history and submitted valid wide rows, the local projected-output correspondence is needed only at steps s + 1 ≥ the issued cut b, with only the earlier live input at s = b − 1 excluded (equal-cut pair operands and zero cuts included); then all four layers' cuts and all 86 upper marks are recovered, and `accept_strict_eq_ok` with first-good across `offP`/`tryP`/`restUP` identifies the examined offer as the selected packet. A unique fixed target under a fresh uniform answer is hit with probability 128,070/2^144. Still owed: the trace-to-instructions link, the selected history at the real address, the zero-start and predecessor cases, the release and probability laws, the owner search and the unexamined event. Paper, unrefereed; 42,012 selector loads and 203,743 ordered cut pairs checked; no Lean claim.

**T4 ring and owner trace, evening of 26 December.** [Ring and owner trace](Uniform2754WorkerThreeRingTrace.md): after the accepted bytes, `Asked.calls` up to and including the first upper draw is the ordered list of 544 ring requests, then the owner root and its parents (4 + a + b requests), with every mark including zero and the guard at degree e = 34 (the image's own convention; the Python checker's e = 33 was an off-by-one, reported and fixed by a contributor); ordinary costs from PC 6496 to 8176 are ≤ 18,593 + 451. §3.3 returns conditionally to `Root.unique` through the generating request at each retained output. Still owed: the upper suffix past the first draw, selection and release, the local protected-output premises for descent, and real issuance and grant provenance. Paper, unrefereed; integer counts and two instruction slices reproduced; no Lean claim.

**T4 byte binding, evening of 26 December.** [Accepted bytes](Uniform2754WorkerThreeBytes.md): a successful exit on `Verifier.image` forces a good A, the actual coordinates, profile, route, digits and token, and a unique canonical read at PC 6496; every accepted byte is recovered from the listed values (36 path slots, four leaf slots and the top slot, radix 65537, the last HT3 mark, five nonces and the 41 sibling quotients). If the opposite value's token equals the mark, `Digest.pick` returns a place, and a reply matching an actual correctly encoded one gives `SigningLog.Contains`. Still owed: the suffix and record invariants past PC 6496, descent including the role and mark correspondence, release provenance and matching an actual issued reply. Paper, unrefereed; the integer bounds and 290 inherited words are reproduced; no Lean claim.

**T4 machine transfer and adjusted payment, evening of 26 December.** [Machine transfer](Uniform2754WorkerThreeMachine.md) bounds the 2,752-byte win at the original Q by δ = 717·2^−142 plus β times the observed trial win, using `machinePrograms`, `replayInstallation`, `redraw` and `renew_mean` on the full D and the `Plan.lost` test on the resulting table; the real compile, including the forgery check, repeats and failed requests, has length ≤ Q − 3, so the verifier needs no extension. This removes the 2,754 Service, `LocalMatches` and the sign filter from the 2,752 route. [Adjusted payment](Uniform2754WorkerThreeAdjusted.md) answers the finding that the tree has no lemma taking a guessing row to not-Certified: it sets the retained fee to 1 on rows where loss or premium is 1 (rows the meter already trims), so `Retained.compare` holds by contradiction and only event (1), a kept win with no guessing row, is charged, through `Family.pays` and the adjusted mean into `comparison_of_recordsP.pass`. Still owed on T4: the physical price and paths, the actual installation and its law, positive-row consistency, inequality (6) (observed ≤ kept + raw), inequality (7) (adjusted residual + raw ≤ gap), replay, verifier descent and byte binding. Paper, unrefereed; no Lean claim.

**Interior second read (partial), 26 December.** An independent reader, using their own check and not the author's scripts, reproduced Interior §1 against the Lean definitions (`totalCost exactRows` charges exactly the union of the events for j 1..27, q 4..28; `splitTotal` is an identity, so the Y, C, G partition removes no draws), the §2 spill (max 3.4e-35) and §6 inequality (1). A second pass by the same reader, again with their own code, then re-derived the §2 witness list (lines 104-128) from the Lean definitions with no error found (the before-j rule, Sites Claim 1, First Lemma 1, `injectiveMarks` through age 9, Lemma 1a, the Sites separation and guard, all Lemma 2 tables, the extra unit at 226-234 and `Wave.verify` on cap28 for q 4..28; Lemma 3a and the Lemma 2 proof by hand only); checked the §3 coverage (0 failures in 14,646 planted First-at-j draws on the 2049 ring, conditional on K); and matched exactly W(k,q) and the spill, U_13 = 202, reach 307, C_h(29), the coverage counts, L_s, the Y inputs, H, the ten Eα, v_J and the Sieve counts and arcs. Still unrefereed: K at loads 4..28, branch 0 (so there is no independent row total yet), and the §4 label deductions and Sites §4 lags. Low is right as a dependency claim, but Interior §§3-6 use the same multi-hit, merged-root and day-fee arguments, so that risk moves into Interior rather than disappearing. Two unstated hypotheses were flagged: the uniform labelled law is not shown to be the installed process, and Low lines 101-102 need the repaired warm rate for dates 28-31, which is not on main yet.

**Item 14, evening of 26 December.** [Trial excess](Uniform2754WorkerThreeTrial.md): given the excess bound U·sumFee ≤ 18,903, the scaled mean ≤ 40,000 and high ≤ 1,150 μG (from the 84 excess and mean cells, the common repair, paired high and the cut deep at 168), the pinned trial on the same `Window.replay` satisfies E mx ≤ c + (18,910 r + 1,970 r²)/(10^6·2^127); all nine windows then fit `validAtOff_point2752_36` and `funded2754Off` directly, bypassing `Window.boundOffAT` and the fee and diagonal columns; the raw mean follows from 18,910 + 1,150. With `WitnessPinnedS` and the weak bill at fuel 2^25 and 26 slots, the mixed result is ≤ 2^−272. Note: `External.sample` and `Scan2754P.tries` are both fixed at 2^26 on main today, and the note does not infer the 2^25 payment from the 2^26 one. Conditional paper, unrefereed; the payment, law, bridge and physical inputs stay open.

**Item 17d, evening of 26 December.** [Setup and cutoff](Uniform2754WorkerThreeRetrySetup.md) closes the start-key gap below on paper: with T = compBlocks on the key's own table (observable from the protected base), setup T + 4 on the good event and T + 3,349,736 for the whole signing run off it give both initial prices z^(T+4)·value2752, so `PrefixEvidence.start` holds with state St ⊕ Unit and the bad branch finished at once; plus a retained-answer residual ≤ (4,578 + 9,410 j)·10^−21, widths combined before `Selection`, and `Plan.lost_bound` with failure totals of 725 (direct) or 1,749 (cutoff) units of 2^−142 against 16,384. Conditional on the machine supplying the top-tree and keygen facts, the visit rules, the cost and path comparisons and the missing-output cover. Paper, unrefereed. Item 17 is now on paper apart from those machine inputs.

**Item 17 (a, b, c, f), evening of 26 December.** [Resampling](Uniform2754WorkerThreeStationary.md) and [Honest retries](Uniform2754WorkerThreeRetry.md), conditional on `RunReach`, `GateCore`, the loaded input with its pool, and `FreshVisitAvg` at the ceiling. Redrawing at a fixed history preserves the mean, the history, the exact decision, the locked answers and the previous price; the charged moves come from `candidate_strong_avg`, with `family_part_core` on restored good tables sufficing. H enters `frames_tail` at 2^25 and 26 slots with paid history prices given the three joint `Quote` inequalities; joint good exhaustion ≤ Pr(G)·2^−395 (an independent bound gives ≤ 99,086·2^−420); history margins ≥ 10,214,987 and 125,493,977 units of 10^−18. Gap found: a good-key `ReadyStrong` cannot supply the all-table `PrefixEvidence.start`; Retry §5 states the exact extra moment on bad tables and a sufficient setup bound. Paper, unrefereed; no claim about actual paths, prices, damage, cutoff or image. 17d remains.

**Item 13's grids, evening of 26 December.** [Product grids](Uniform2754WorkerThreeProductBand.md): an independent replay of both published grids at all 40 Product cells (all 80 exact quote and mean pairs match), the 16 terminal means and 3 exceptional histograms, and a paper proof that the two clipping orders agree on lanes 0 through 18 at every root (dyadic support shifts ≤ 8 + 8 + 11 plus quota ≤ 3 cannot reach 48 before the block-3 rank), so the final reads are identical even though 15,267 of 31,066 root entries differ at the earlier clip. Paper and arithmetic, unrefereed; no aligned receipts.

**Items 5 and 10 on the direct route, evening of 26 December** (math worker's dependency check, no new note). Item 5: the Low and Interior notes choose the actual Y, C, G by `splitTotal`, and Interior sums positive site and run records at fixed masks across the whole prefix and tail; at lag ten the EarlySites term is an unconditional transition excess 2^(11−d) − 1 at a prescribed site, so no last-log partition, last-day synthetic substitution or left-endpoint freshness condition is used. Item 10: the [D bound](Uniform2754WorkerThreeLarge.md) §1 applies exactly for 28 < q < edgeCut k (q ≤ 68, 72, 73) with the original labels and no load grouping; at dates 36–39 only Guard (1) at fixed load on sizes 3–10 and Deep (5) at size 11, at 40–43 only Guard (2) for the sum, so `ordered` is a date and size predicate with no projection, `DeltaPriced` or selector, and the current `ReceiptCut.large` is that inequality. Both items' earlier obligations are therefore superseded for `ReceiptCut` on this route (not proved).

**Item 11 on paper, evening of 26 December.** [Product events](Uniform2754WorkerThreeProductEvents.md): `FourStep.portion_full` derived from the public `exactCredit`, `occupied` and `entrySum` on labelled paths; per block `ChainBins.arrivals` = m, `Contacts.charge` = m − min(1, e), and the actual exponent A_j = m − e from `eventUsed`, `eventExtra` and `blockLabels`. This gives the ordinary physical rank law on the current continuation (direction and mask counts, forced bit, first entries, lane zero) used by the Product steps, with no domination of the old row and no private module. 524,544 four-slot cases replayed. Paper, unrefereed.

**Item 12 complete on paper, evening of 26 December.** [Product steps](Uniform2754WorkerThreeProductSteps.md) proves Eq. 4 of the root note, hence `rootCost` at exact offers: the quota comparison of Product pairs on each retained record before any supremum, the scalar bound at first failure, all refunds, detailed exits, cumulative maxima, the chord before rounding, and combined against preliminary clipping. With the guard, quota, scalar and root notes below, item 12 has a paper proof under `nuWtProd`/`ZProd` with full radii; the guard-to-receipt comparison also needs the corrected `Pinned4P` clause (landed) and the actual receipt. 5,863 rows reproduced. Paper, unrefereed; no Lean.

**Item 12, the root, evening of 26 December.** [Product root](Uniform2754WorkerThreeProductRoot.md): `hfeeAt` for all θ ≥ 0 under `nuWtProd` and `ZProd` (depth-four group split, `creditSum`, no root-share Jensen loss and no second division by the site share), `ScalarRootBound` for k0 ≥ 9 via the scalar note, and `rootCost` reduced to Eq. 4 at exact offers: D(k0, r) = CstPhysV2(0, (k0,0,0,0,0), r) / (ρ^(q−k0) 2^172) for 1 ≤ k0 ≤ 8. Use the polymorphic V2 `OfReceipt` theorems with this law, not the `FromReceipt` wrappers. Paper, unrefereed. The remaining comparison is Eq. 4 itself (the detailed steps).

**Item 12, the scalar root, evening of 26 December.** [Product scalar](Uniform2754WorkerThreeProductScalar.md): under `nuWtProd` and `ZProd`, the ordinary physical continuation is at most (111/100)^(2x+2y+2h+w) T_j(k), hence `ScalarRootBound` for k0 ≥ 9 by the site split, and Eq. 5 pays exactly the linear upper bound at the first discard with the previous refunds. It needs the full radius tables and regenerated banks (the cells (7,16)–(11,32) at f63d6fea miss 1,397 positive radii and are superseded); `--compare` checks a cell tree against all 8,616 scalar and 75,648 radius integers of the 40 cells. Paper, unrefereed. Root and the detailed steps remain.

**Item 12, quota and late pairs, evening of 26 December.** [Product pairs](Uniform2754WorkerThreeProductPairs.md): one admissible history and quiet witness per full run record for all fee differences; for b disjoint pairs with one late member each, E[1_R 1_agree f(G)] ≤ W d^c η^b L_R(f) with η = 40/(39·16(u − 1)), giving the four `quota` weights of the 40 Product cells. All 718 quota rows agree with the published cell tables. Paper, unrefereed. Root and site, scalar and the block proof remain.

**Item 12, the guard, evening of 26 December.** [Quiet helpers](Uniform2754WorkerThreeQuiet.md): a paper proof of `QuietSurvivorLink` for all three widths; an exact witness that `hGV2` fails under `validWitnessV2` as it stood at f63d6fea (at q = 6, u = 16, s = 0, lane 0 the required ceiling is ≥ 11,676,396 against the priced 154,919); and `hGV2` for every supported terminal state and lane once the pinned clause requires a fixed `Pinned4P` prefix (the Lean fix has landed). Paper, unrefereed.

**Items 6 and 8 on the direct route, evening of 26 December.** [Low bill](Uniform2754WorkerThreeLow.md): on the direct route neither item is a separate bill. The joint interior bound prices the whole union for j = 1..27, loads 4..28, after the witnesses are fixed (`exactValid` by reflexivity, then `splitTotal`), so the H3–H5 local claims, D1, the separate classes and the missing stop, prefix and tail bills are not needed there; load 3 uses `tiny`, dates 32..43 are covered by the late notes and `weightedIncompleteClosed`, and dates 28..31 by the four-layer receipt with its repaired-rate condition. This supersedes those local claims on this route only; it does not prove them.

**Combined receipt, evening of 26 December.** [Combined receipt](Uniform2754WorkerThreeReceiptSum.md): with today's paper bounds (F, the joint interior Y + C + G by `splitTotal`, E, D) at K = 5713, ℓ ≤ 4,192.669 μG natural (4,194.051 paid); even keeping the old F and E allowances, ℓ ≤ 4,256.303 and M1 ≤ 9,711.806, regular ≤ 19,290.756, mean ≤ 37,648.142, high ≤ 1,089.997 (with paired high 109 and H = 168), pool ≤ 20,380.752. Choosing a = 19,573 and dd = 1,090 passes both K-ledger tests: 20,663 ≤ 21,150 and 1,090 ≤ 1,150. The window test is separate (it needs z ≤ 348 if B + P ≤ 3,200). Conditional arithmetic: it rests on the paper bounds, the cited statements, the per-cell proofs, F's repaired rate being installed, and a combined Lean build; no Lean claim.

**Y + C + G (item 7), later the same day.** [Interior](Uniform2754WorkerThreeInterior.md): a direct bound on the whole interior, `totalCost exactRows ≤ 2,132,570,680 / 2^20 < 2,033.777886 μG` (j = 1..27, loads 4..28, original loads, exact unresolved masks, one dated arrival), hence Y + C + G by `splitTotal`; about 721 μG under the pair-plus-gap allowance of about 2,754.9. Independent of the old mixed and pinned pricing; no per-cell or class bound. Paper, unrefereed; all 75 width and load pairs reproduced.

**Item 3's physical factors, later the same day.** [Refined factors](Uniform2754WorkerThreeFactors.md): for each live pending history, an explicit bound Σ min(a_i v(i), b_i) on the expected charge from each helper's joint answer distribution (all pins, earlier negative answers, the right bit), exact on the remaining paths and tests, with a 17-tail criterion for checking a proposed block price. It does not claim that the old trial coefficients pass everywhere. Paper, unrefereed; 40 conditional histories checked.

**E, later the same day.** [Late direct](Uniform2754WorkerThreeLate.md): the pooled direct term over the twelve late dates is at most 665,816,948 ticks on paper (main's `satDirect` with explicit invoices for all 66 high roots, plus the twelve low statement totals), below the 723,609,753 the batched route needed. With `weightedIncompleteClosed` and the projection O1 = 89,609,654 this gives E ≤ 1,140,215,916 / 2^20 < 1,087.394635 μG, about 56.6 μG under the batched 1,144. The projection O1 then followed on paper ([Late projection](Uniform2754WorkerThreeLateProjection.md): all 50 exact plans built and checked from public inputs, no float input, pooled projection ≤ 89,133,172 ticks), so E ≤ 1,139,739,434 / 2^20 < 1,086.940226 μG with every input paid on paper. Unrefereed; no Lean edits.

**Items 5a and 5c, later the same day.** [Earlier answers](Uniform2754WorkerThreeAnswers.md): the 1/511 lag-ten parent bound does not extend verbatim to every exact refined history. At non-root ordinary age 10 a final negative Immediate answer raises the parent rates to 1/510, 1/1021 and 1/1022, each attained on a legal history; earlier negatives keep the old ordinary rates. The note adds a separate exposed-origin table and a weighted positive-pair comparison before the query. This does not refute the combined price; no aggregate bound is claimed yet. Paper, unrefereed; 3,560 rate rows and 11,260 geometries checked.

**Item 5b, later the same day.** [Left endpoint](Uniform2754WorkerThreeLeft.md): for complete lengths 3 to 10 the left endpoint's turns stay fresh on the refined pending transcript through day j+9, which gives the joint old-child / resolve rule at the last day and a three-atom price at heights through eight; conditional on the actual branch bounds (the comparisons stay open under item 4). Paper, unrefereed; 2,093,056 last-child cases checked.

**Item 10, later the same day.** The large deep term D has a direct paper bound at the actual loads: [Large](Uniform2754WorkerThreeLarge.md), 10^6 · largeBill (during deepRate) ≤ 520,025,277 / 2^20 < 495.934751 μG, against 569.156 μG for the grouped route, with no ordered selector, grouping, reserve or OneTerminal. Unrefereed; no Lean certificate yet.

**Item 3, later the same day.** The H1 projection has a paper equality: [pending sites](Uniform2754WorkerThreePending.md). The event for the pinned sides test splits exactly into a sum of independent per-label products over refined actual exit-key histories, with the unfinished tests carried as a set of at most 2,049 pending sites; integer checks on 300,000 small-ring comparisons and eight full-ring examples. A physical bound on the refined factors is still needed.

**Item 4, later the same day.** The right-hand lemma now has a paper proof: [a target-dependent price for a padded block](Uniform2754WorkerThreeMixed.md). It covers nonnegative target-dependent kernels, exact front slots, overflow and each +2 warm shift, and is used at the final line of `Replay.middle` under a mixed physical hypothesis. It also explains why the old `MarkerStep` with constant masses cannot express these terms. The comparison from a pinned history to the free experiment remains a physical obligation. The math worker also found two implementation defects in the trial pricing (a forbidden-day fee of 0 at overflow that should be 1, and an entry-cache loop that drops the top mixed coefficient); a third, a 176-bit packed send lane that could not hold the target-weighted sum. The tables are rebuilt with exact integer coefficients ([mixed rows](Uniform2754WorkerThreeMixedRows.md): 5,565,024 coefficients, with 192-bit send packing). The conditional trial total for the three-block entrants after all three fixes is 2,086.770807794 μG, 2.550563528 μG lower than before.

**Item 17e, later the same day.** A reader found that the image instance cannot be built as `CandidateImage` is stated. Its `head` and `bodies` use the `SignLoop.Counter` framework: counters in x18, x19 and x20, kept stable across the visit, with a fixed code tail. `SignImage2752` keeps the index in x25, the limit in x26 and the paid count in memory at 0x18d8, and it overwrites x18 on its first scan instruction. The machine half of `CandidateImage` must be restated over SignGate's `Live` and `Piece` with a trace, and `run_of_image` re-proved on it. For item 1i, the dispatch already equals `Digest.pick mark` given `Ready` and `TargetReady`. Still missing there: a scan-agreement corollary, the history filter (the `Marked` content), what the routine at 0x1564 computes, and `TargetReady` from startup.

A second reader checked every item against main at 6f76c37782 (reading only). Status: **done** means proved in Lean with no open hypothesis the row does not name; **interface only** means the statement is in Lean with the physical content as hypotheses; **open** means no Lean statement. Where this table and the ordered list above disagree, this table is the current one. Notes: item 9 above cites `posted_deep` and `Repair.linear`, which exist nowhere on main; `Uniform2752M1` is the Lean for it. Item 15 is done. Items 2, 7, 8, 9, 12 and 13 now have Lean interfaces. A reader also found that none of the six receipt terms has an unconditional numeric bound on main (F, Y, C, G and E have conditional ones; D has none).

| # | Status now | Lean on main | Is the tag still right? |
|---|---|---|---|
| 1 law | **partly done**. 1a-1e are definitions with `law`/`accepted`. 1g and 1h are proved unconditionally. 1f is proved unconditionally as joint uniformity in `Uniform2752DigestFields` (26 Dec): given a selected place, the route (owner, turn) and the rank digits are jointly uniform; "clocks" has no content beyond the ranks, and `starts` is the census notion, not part of 1f. 1i (the signer's agreement with the layout) is open. | `Uniform2752Digest{Layout,Census,Rates,Frame}`; `DigestTagged` (`tagged_law`, `tagged_eq`, `caps_raw`, `caps_scaled`) | "writer now" is right for 1f and 1i only. Say 1g/1h are done. 1i can now target `SignImage2752`. |
| 2 common receipt | **interface only**. Clause 2 (both raw deep bounds as one conditional theorem) is done. The six bounds under one law are all hypotheses; the warm input has no valid bound (T2). | `Uniform2752Receipt`: `Receipt`, `.small`, `.deep`, `largeBill_during_le`, `.largeCut`, `ReceiptCut`, `.toCut`, `ReceiptCut.small` | **Stale**. The writer part is done, and what remains is math. New tag: "paper (the six bounds, the warm input); Lean interface done". |
| 3 H1 projection | **open** | No 2,752 declaration. `restPrefix` occurs only in 2,754 `ChainRepairPhysical{Splice,Pass}`. | "paper" is right. |
| 4 pinned block charge | **open**. `MarkerStep` and `Replay.Markers` are hypotheses, and `fixed_block` assumes start-of-block status. | `OrdWindowStep`, `OrdWindowModel`, `OrdBellmanBlock` (2,754). No mixed padded right-hand lemma under any name. | "paper", plus "writer now for the right-hand lemma": still right, but nothing has been written. |
| 5 boundary rates | **open** | none | "paper, then writer" is right. |
| 6 H3-H5 | **open** | none | "paper first" is right. |
| 7 three + complete | **interface only**. The partition is exact. Y and C are fields, priced only on paper: the forecast pair is 2001.235455. | `ChainPhysicalInvoiceSplit` (`totalCost`, `tripleRows`, `otherRows`, `gapRows`, `splitPrice`, `splitTotal`); `ChainPhysicalInvoiceBudget.lowBill`; `Receipt` fields | **Stale**. The aggregation is already in Lean. New tag: "aggregation done (interface); prices paper". |
| 8 remaining low | **interface only**. Assembled: `Edge.late`, `Edge.checked ≤ 9199/10^9`, one guide, 0.123 once. Stops, prefix and tail bills are not cited. | `EdgePrice` (`late`, `checked`, `edgeSplit`), `DeepSplit.gapAt`, `Receipt.small`, `physicalLow` | **Partly stale**. "Writer for assembly" is done. Keep "paper for stops, prefix, tail". |
| 9 M1 | **interface only**. `Uniform2752ReceiptSum` (27 Dec) does the combined receipt arithmetic at today's paper inputs; F, Y+C+G, E, D, V, H and the fee and grid ceilings stay named and are not yet tied to `ReceiptCut` or their source theorems. `M1 l = 5713/4379·2786.815191 + 5713/4002·l` and `paired_candidate` (≤ 3,636) are proved. The low and large deep charges follow from a `ReceiptCut`, whose six terms are inputs. | `Uniform2752M1`: `M1`, `receiptTotal`, `charge_rescale`, `paired_candidate(_round)`, `m1_screened`, `m1_prices`, `m1_charges`, `low_le_M1` | **Row is wrong**. It cites `posted_deep` and `Repair.linear`, which exist nowhere (the M1 header says so). Replace them with the M1 names. The writer step is done; what is left is the receipt inputs. |
| 10 high D | **interface only** (27 Dec). `Uniform2752LargeCut` proves the cut and the four-way split, and `Uniform2752LargeSweep` proves the Sweep row from named script inputs (hR and three width sums). The q < 46 rows and A stay named. Consumers still take `largeBill (during deepRate) ≤ d/10^6` as a hypothesis. | `Receipt.largeCut`, `ReceiptCut`; `Alias29Balance.pricedBalance` (consumer) | "writer for the conditional part" is right; nothing has been written. "Paper for the schedule" is right. |
| 11 ordinary one-row law | **interface only**, through Product. `Product.Model` (`term`, `recur`) is the physical hypothesis. `FourStep.portion_full` is **not on main**, and `ChainBins.arrivals` is at `Uniform2754ChainBins:34`. The refined page's second-version route (`CstPhysV2`) supplies `Model` for the 40 cells; its Lean is being written. | `Uniform2752FinalPProductReceipt` (`Model`), `FinalPCstDefs`, `FinalPModelTerm`, `FinalPStatusMix` | **Questionable**. "Writer now" names an object that does not exist. New tag: "paper (actual activations); writer for the CstPhysV2 modules (in progress)". |
| 12 Product comparison | **interface only**. The positive-part induction on the store is proved. The physical comparison (`Model.term`/`recur`), `rootCost` and `hfeeAt` are hypotheses. Pieces landed: quota (`CoreQuota`), guard (`GuardFee.guard_fee_le`, `GuardHistReplay`), clipping (`cl`). The late-pair bound is not named. | `ProductReceipt.Receipt.bound`, `lane_of_receipt`; `ProductStore` (`Supported`, `stepSum`, `StepHolds`, `cl`); `ProductCellBounds`; `ProductAssembly.tables_of_receipts` (and the B and C variants) | **Stale**. Lean exists. New tag: "Lean interface done; paper for `Model.term`/`recur`/`rootCost` (refined page); writer for the v2 modules". |
| 13 band and grids | **interface only**. `CellTableC` / `toData` take a table plus the three math fields. The 44 aligned cells come through `Certified P` with no extra hypothesis. No concrete 40-cell table instance is in Lean. | `ProductCellTableC`, `ProductAssemblyC`, `ProductCellBoundsC`; `generators/CandidateOrdinaryTables.py` (main, 26 Dec, `1382c37c38`) with `data/CandidateOrdinaryTables.sha256` | **Stale**. The generator and its manifest are on main. The product recurrence is now defined (`ProductStore.stepSum`/`StepHolds`). What is missing is the generated Lean `CellTableC` instances for the 40 cells, and the tie of the 44 packs to their source pages. |
| 14 excess and scale | **interface only** (27 Dec). `Uniform2752FinalPTrialFunded` proves the trial mean under the funded amount on all nine rows (kernel-checked), and `Uniform2752FinalPWindowFunded` proves loaded ≤ q/2^127 at q ≥ 380688. The marginal and distinct-place bounds (hL, hM, hH) stay named. The step to (3) at q ≥ 100, the raw-mean section and the fuel section are not in these modules. | `M1.excessTotal`, `meanTotal`. There is no marginal or distinct-place bound under any name. | "Writer for algebra; paper for the trial transfer" is right; only the totals' definitions exist. |
| 15 window budget | **done** as arithmetic, including the page's identification. `m1_window` writes `a = L + z`, `d = B + P` and uses `s = 5713/4002` directly, which closes ReceiptMap E3 and E4. | `Uniform2752WindowBudget.windowBudget`; `M1.m1_window`, `m1_window_iff` | **Stale**. Mark it done; this "closes the priced ledger only". Note: `FinalPLedgerPoint2752LP.ledger_point2752LP` uses `a+dd ≤ 22400`, against 22451 here, on purpose as a 1-tick reserve variant. It is a different statement; mention it so nobody conflates the two. |
| 16 program connection | **open** (P-line top). `law_fixed` is proved with no hypothesis. `top_of_experiment` leaves `okRun` (`LocalMatches`) and `ideal` open; `loss` and `global` are not supplied. | `Uniform2752FinalPSupply` (`law_of_seeds`, `top_of_experiment`), `FinalPLawFixed` (`law_fixed`), `FinalPSchedule` | "Local comparisons open" is right. Add the two P-line modules as the Lean that now exists. |
| 17 completeness and moment | **partly done**. 17a, 17b and 17f are found. 17c (stationarity, retention) and 17d (damage, cost, key split, cutoff) is interface only (27 Dec): `Uniform2752RetrySetupPrice` and `Uniform2752KeyFailure`, with the `Plan.lost_bound` inputs, the Family or split fields, the first inequality of (2) and the Δ bound named. 17e (image transfer) is conditional on an image instance. | `Uniform2752RetryH` (`H`, `H_recurrence`, `tail`), `RetryPrefix2752`, `Uniform2754RetryFrames.frames_tail`, `PaidPrefixRefresh`; `CandidateImage`, `gives_up_joint_of_image` | "Writer now" is right. Also **stale**: the LawMap's "an image nobody has supplied" no longer holds, since `SignImage2752` and `VerifierImage2752` are on main. The instance of `CandidateImage` from them is what is missing. |
