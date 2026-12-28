# Old signer limits and the 2,752 acceptance boundary

At 9c1cc19ad2 the verifier has no test of the number of offers
made by the signer, or of the sizes of the signer's child arrays.
The security proof does use two old offer counts as **sufficient
prefix lengths**. Preserve that use when changing the search.
A changed submission still needs its own machine and reader proofs.

## Verification

In [the integer verifier](../../tools/check_verifier_image.py)
`profiles` stores the moduli, including 128 and 124. The field radices
in `layout` use these moduli. Neither function takes output counts.
`unpack` enforces canonical encoding. `Model.run` consumes the
digest, decoded fields, siblings and reconstructed roots. There
is no serialized list index or trial count. From check_hypertree_2752
the model uses HITS, SUMS and visits, independent of OFFERS.
Keep the moduli, targets, nonce and carry ranges and verifier image
unchanged. In [VerifierLimits2752](../../src/VerifierLimits2752.lean)
even the resource statement quantifies over arbitrary kg and sg.

Run `python3 -I -B docs/reduction/scripts/fs_owner_limits.py` for the
[file-by-file list](scripts/fs_owner_limits.py) with each literal
found. The 249 Verifier modules have none of these whole decimal
tokens and no .offers, mTop, mCap or JoinTails references. The
script includes comments and generated rows. It counts each module
once per value, accepting digit separators.

| Value | 9667 | 2319 | 1183 | 10611 | 2430 | 722181 | 898520 | 10988 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Modules | 25 | 27 | 37 | 15 | 16 | 71 | 25 | 21 |

This is a source audit. Imports alone overcount dependencies,
since CountScreen.data also supplies the verifier's decoding fields.
Literal searches miss computed limits, packed data and aliases.
The [synthetic replay](FSOwnerReplay2752.md) is a separate functional
check. Neither check establishes a machine equivalence theorem.

## Security accounting

Follow [SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean)
Reader2752 through [MaskFirstFacts](../../src/Uniform2752MaskFirstFacts.lean)
UpperFacts and OwnerFacts to [MaskRows](../../src/Uniform2752MaskRows.lean)
FirstPass. The pairs field embeds the first O positions into the draw
table, with O = (data ℓ).offers. The issue premise says that off short,
if the strict scan on those O answers issues before consuming its
fourteenth refusal, the upper block cannot certify a completed zero,
or the owner has exitOne. FirstPass.first uses the contrapositive.
It imposes no restriction on how many more words a successful
execution may draw when the prefix fails. CarryPath.baseline and
CarryTable.combined price that prefix. MaskScan uses the same index
size. Keep ScreenCensus.data at 722181 and 898520 for layers 0 and 1.

Here is the prefix argument for the changed machine, conditional on
the frame and local execution premises of [Local rows §§1–5](Uniform2754WorkerThreeLocalRows.md).
Define short by the **old** arrays on the same indexed supplies.
Off short, until the O-th offer or earlier decision each called
frame can supply its requested entry within the old capacity.
Induct on height. At a tip use the same nonce or menu index. At a
join, step 2j visits partners below j and step 2j+1 through j. Thus
the old child square comes first, including its last comparison.
The saved cursor resumes at the next comparison. No request through
the last needed match crosses an old child limit. Enlarging a bound
therefore changes no value read before this boundary. Translate
pointers by frame and ordinal. This requires the enlarged buffers to
be disjoint and the hash packets independent of their physical base.

For the judge, [unitPolicy](../../src/Uniform2752MaskRows.lean) fixes
both request and wide, and its next state is unit. Hence Policy.step
in CarryPath is independent of remaining offer fuel. Induction on
[exhausted](../../src/HonestRetryTape.lean) shows that a false result
on a prefix stays false on any extension with the same refusal budget.
Issue is immediate. Skip uses the induction at the same refusal
budget and retry at one less. The zero-budget bases cannot be false.
In particular an issue at O survives and the changed status-4 handler
cannot be reached before it. This proof would not work for an
arbitrary fuel-dependent policy. Only old-prefix collisions enter
short here. Do not substitute the looser enlarged collision budget
into the security loss premise.

The argument supplies the direction needed by issue. It leaves the
machine realization of the premises, draw embedding and classifier,
the new run domain and the reader for the changed submission to prove.
In particular keep the old accounting rows separate from exact-length
statements such as OffersCount and any use of the whole paid search.

## Signer migration inventory

The script partitions all 120 files. This is an audit list, including
templates and numerical coincidences. Do not globally replace literals.

* The 17 machine and cost files cover SignLowerRows and Startup,
  SignOwner frame, credit, descent, pair and prefix proofs,
  OfferAllowance2752 and OwnerMenuBound and Price. Regenerate
  owner_image_2752 and ht3_image_2752 ROWS[0], the signer image,
  instruction addresses and proofs of limits and frame offsets.
  Recheck costs and the admission byte total in Images2752.
* Among the 52 Uniform2752 files, redo exact signer instantiations
  of Profiles, SignerShapes, SignerTables, OffersTree, Trees, Levels,
  LevelsPlan, JoinTails and the Owner, Priced, LowTables0, PriceTables,
  Strict and TreeCost families when used on the enlarged search.
  The old certificates can still witness old prefixes. Separate the
  old Bridge and ScreenCensus accounting from new full-run costs.
  Recheck Search, Loop, TreeSupply and Carry users of .offers even
  where there is no decimal literal.
* The shared child ceiling 10988 must cover 12250. Review Trees.valid,
  Levels, LevelsPlan, Raw, Source, LimbSet, NetworkClash, TwoPass,
  LowClashCounts and LowClashLink. Replace derived maxima such as
  21976 by 24500 where used globally. In scripts/budget2752 check
  shapes2752.valid, root2752 and strict2752 separately. HT2's own
  10988 and the corresponding CapBlock2, CapsHT2 and LowTables2
  certificates do not change.
* The 38 Alias29 and Uniform2753/4 files include the old shortage,
  calls, image and search models. Port only the needed signer
  specializations. The 11 LowTables1 and TopTables hits and two
  RimArithmetic histogram hits are other data. Changing HT0 and the
  owner does not change those rows.
