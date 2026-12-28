# Physical signing law at 2,752, by hypothesis

This crosswalk records the intended inputs of the physical moment
bound. The section names refer to [Image](FSOwnerImage2752.md),
[Prefix](FSOwnerPrefix2752.md), [Redesign](FSOwnerRedesign2752.md),
[Coupling](FSOwnerCoupling2752.md) and [Count](FSOwnerCount2752.md).
The interface names below identify obligations. The local execution
and distribution premises are still needed for the candidate image.

| Input | Mathematical source | Remaining application |
|---|---|---|
| (a) Selector.skip | Prefix, Pair mass and exact exclusions. Image §2 and feeSkip in §4. | Show log plus bitmaps implement exactly the four exclusions. A rejected digest or exclusion spends one scan call. Each exclusion fixes d, so the additional mass is at most acceptance times j/360. |
| (b) Selector.fresh | Redesign, Physical recurrence. [CallsCensus](../../src/Uniform2754CallsCensus.lean) accepted and width_law. | Drop the fresh restriction only on a nonnegative majorant defined for every selected digest. Average the single width factor by its unconditional weighted mass. |
| (c) Selector.shared | Prefix, Pair mass and exact exclusions. Redesign, Physical recurrence, the three m factors and 6/5 comparison. | Partition by the longest previously reached upper prefix, then bound each stratum by a union over the history. The address projections are d, (c,d), (b,c,d), respectively. |
| (d) FreshVisit and SharedVisit, play = v.attempt | Image §§3–5, especially ReadyHistory and paidPrice. [Failure scope §2](Uniform2754WorkerThreeFailureScope.md), Coupling §§1–5 and [Local rows §§2–4](Uniform2754WorkerThreeLocalRows.md). | Construct the product law and equality of actual launches at each reached cut as detailed below. |
| (e) Fresh owner and HT0 stagePrice | Prefix, Loss under projection. Redesign, Calling limits and Two nested prefixes. Count §§2–4 and [Second](FSOwnerSecond2752.md) for the old owner success comparison. | Identify the old-prefix success charge on the unchanged part of the trace. Use the enlarged hard cap on the exceptional part. Supply the carry-uniform fresh offer law and the certified changed joins. |
| (f) Fresh HT1 and HT2 stagePrice | Image §5, Redesign, Physical recurrence at i=2,3. Local rows §§3.3–5 and [BridgeStrict](../../src/Uniform2752BridgeStrict.lean). | Reapply the strict success comparison with the actual fixed input and phase costs. Include refusal 14 as a local miss. A bound on failure probability alone does not bound the success moment. |
| (g) Replay debit and success | Prefix, Completion and cost. Image §§4–5 replay. [Upper inputs §6](Uniform2754WorkerThreeUpperInputs.md). | Prove equality of each reached choice and charge the entire hard factor on every replay. A truncated prefix pays at most that charge and cannot supply a retry. |
| (h) Frame | Image §§1–2 and §§4–6, Coupling §1 and Redesign, Open image and law inputs 4–5. | Supply both memory preservation and packet separation, the actual fee through each cut, resampling on every live history, setup and terminal charges. Re-establish all of these on the same code. |

## Product and execution in (d)

Fix the digest, setup, history and locked replies before drawing
unexposed cells. Attach a failed record to exactly its reached
search blocks down to and including its failure. At the next
eligible address, locked blocks on its chain are an initial
segment. A locked failed block would have excluded that address.
A locked owner would have ended the run or excluded the whole
position. Thus at least the owner is fresh.

For a fresh visit partition the remaining coordinates by the
four disjoint packet blocks B3, B2, B1, B0 and the exterior.
Restricting a table to these sets and pasting the restrictions
back are inverse maps. Counting fibers gives the uniform product
at fixed exterior. For a shared visit keep locked replies fixed.
If a four-factor presentation is required, add independent dummy
copies at the locked indices and ignore them in play. Every
unlocked tuple then has the same number of lifts. Never replace
the actual replay replies by dummy answers.

The factorization applies to a history determined by its locked
coordinates. Conditioning additionally on the next outcome or
on an unrecorded future call would require a separate argument.
For each input tuple compare play with the physical attempt in
HT2, HT1, HT0, owner order. Induct on the reached cuts of Image
§4, preserving the carry and path pointers, the local refusal
counter, and all previously locked replies. A zero stops at that
cut and records that block. A one passes the actual selected
output to the next cut. The local status-4 branch goes to miss.
This is the execution equality required before averaging. To
evaluate the mean, integrate only the fresh tail from the owner
outwards, with the higher operands fixed at each integration.
Pay the replayed prefix deterministically.

## Rate used in (e)

For either changed stage let E be the old shortage, R the enlarged
repeat event and G the enlarged shortage on the changed joins.
Prefix bounds Pr(E ∪ R) by L using the projection, and Redesign
bounds Pr(G) by 1/8192. Use

    F = L + (1−h)^N + q^14 + B/8192.

Here q denotes the conditional rejection bound. The final term
uses (1−h)^O ≤ B on a distinct old prefix. No independence
between E and G is needed. The success comparison retains the
old unconditioned success charge and adds the new hard factor
times B. This is separate from the short event at the old
security prefix in [Limits](FSOwnerLimits2752.md).
