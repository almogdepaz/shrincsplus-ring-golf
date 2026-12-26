# Existing Lean for the T4 notes' owed items

A referee (read only, 26 December, at main 82f5916f) listed the owed items of the T4 notes (SignerSlots, VerifierPrice, UpperCuts, Bytes, UpperTrace, Machine, Trial, Adjusted, Selection, UpperInputs, LowerInputs) that are already stated, wholly or in part, by a Lean declaration on main that the note does not cite. Format: owed item | declaration | file:line. "exact" means the statement is the owed claim; "part" means it covers a named piece; the last line of each block says what has no Lean.

This list was found by searching names and reading statements. Nothing was built, and no axiom check was run. Before citing a find, check its hypotheses against the note. Note the caution under Machine: several templates are stated for the 2,755-byte `candidate`, not for 2,752.

For the lower-inputs injectivity premise (`Opening.sound`/`valid`, `restoreOwner`, `agreedRoot`, `applies`, `exception_loss`, `clash_bound`), see the record in [CandidateObligations](CandidateObligations.md).

```text
Read only: no build, no edits, no scripts.
Repo at main 82f5916f. Method: I listed each note's owed items (the
note itself plus its CandidateObligations status paragraph). I
searched src/ for declarations and opened each hit to read its
statement. I grepped the note to confirm it does not name the
declaration. I re-read the key finds myself. The rest are from
read-only search helpers, with their file:line spot-checked.
"exact" = the statement is the owed claim. "part" = covers a named
piece. The last line of each find says what is missing.
Format: owed item | declaration | file:line.

== SignerSlots (strongest; these are SignImage2752 routines in
namespace Alias29.U2752.Signer.*, with entry PCs equal to the
note's) ==
- s2 save_top, S(j)=0x50000+32j, relocated halves | SaveTop.run
  (+Done, Done.pair, Saved) | SignSaveTop.lean:207. exact:
  Steps 14382 + Done.
- s2 inherited divide 151c..1560 | Startup.divmod128_64_spec
  (StartDiv:380) + SignHT3Divide.divide_at | SignHT3Divide.lean:22.
  exact. Also gives the mem frame and RegsPreserved.
- s4.2.3 q(m,y) carry/no-wrap | SignHT3Divide.divide/encoded |
  SignHT3Divide.lean:116 (defs 31-40). exact, HT3 only.
- s4.2.3 bound q < 2^104*pathRadix(m) < 2^128 | Verifier.
  path_roundtrip, path_moduli | VerifierPathDigits.lean:32, :19.
  exact. The referee settled this by hand "by the same argument";
  it is already a lemma.
- s4.3 modulus lists, total length 36 | Verifier.moduli, profiles |
  VerifierImageData.lean:61, :93. exact (decide +kernel).
- s4.1-4.2 HT3 descent and its frame | HT3.to_ht2 (+Output,
  Output.keep, Protected) | SignHT3Path.lean:123. exact for HT3:
  n<=5523, c<=5634, frame on Protected. No to_ht1/to_ht0/owner
  analogue exists.
- s4.2.1 F139 write + saved heap unchanged (the "Stores.Keeps
  misses it" point) | SignHT3Top.first, Opposite, Children |
  SignHT3Top.lean:157. exact.
- s1.3/s6.3 frame from last store to pack | SignReveal.Frame.saved,
  join, copied, walk | SignReveal.lean:54,50,82,98. part: the frame
  calculus on [0x70000,0x72000), not per-routine instances.
- s5 opening copies F2/F3/F138 | SignOpening.run |
  SignOpening.lean:122. exact (entry 0x73b4).
- s6.1 per-field call contract, reject exits | SignPackCall.call,
  checkedCall, success, cost_le | SignPackCall.lean:139,98,73,92.
  exact (c<=432, x3-24, return via x31).
- s6.3 exit, output = buffer | PackTail.enter, assembled, accept,
  refuse, nonzero, zero, rejected | SignPackExit.lean:30,46,67,76,
  98,111,128. exact: readBuffer t 80 2752 = signature s.
No Lean found: "data actually produced", search records matched to
log releases, the s7 agreement assumptions, and HT2/HT1/HT0/owner
frames.
I did not confirm that `image` in these files resolves to
SignImage2752.image. The namespace and PCs suggest it does.
== VerifierPrice ==
- s6 final sum 204005+293410=497415 < CYCLE_LIMIT, compression
  limit | VerifyStages.candidate_limits | VerificationStages.lean:
  206. exact given Obligations at o=204005 (o<=256990). The note
  cites VerifyPlan.candidate, not this.
- 2,257 blocks on every input, malformed included |
  Draft.worst_case_2257 (+candidate_raw_bound :66) |
  Uniform2752VerifySegments.lean:87. exact, same Obligations
  hypothesis.
- the "30 cycles merge" constant | PathMerge.counts |
  PathMergeCode.lean:118. exact for the constant: 17 + 13 = 30;
  image merge = prepare ++ [0x73] ++ reduce (VerifierImagePath:28).
  Steps lemmas still need CodeAt with the RET word, so the inline
  step lemma is still owed (the referee's point stands).
- the "cut 512" constant | VerifyPlan.coupled / Cycles.deep |
  VerificationBlockCount.lean:31. part: 2*Cycles.deep 0 = 512 is
  used there, so 512 is backed. coupled is inside the note's cited
  range but not named.
- s4.2 "z queries per folded column" | FoldRound.decoded, chain |
  FoldRoundChain.lean:130,111. part: fee+21 per round. I could not
  reconcile this with the note's 23 per step. Unresolved.
- s4.2 pair writes 6*15 (+13) | PairWriteSpan.price |
  PairWriteSpan.lean:78. part: word counts only.
- issuance / covered | Verifier.Paths.fields,
  MachineEvidence.ofTraversal | VerifierEvidence.lean:28,44. These
  are interfaces that name the hypothesis, not a proof.
No Lean found for the actual run of VerifierImage2752 (only the
Obligations interface), for parsed-issued => successful exit, or
for the owner-root 42 and folded-column 42 constants.

== UpperCuts ==
- s6 128070/2^144 under a uniform answer | Alias29.SearchCost.
  card_allowed (generic N,C,K,t,s) / gate_mean | Alias29Gate.lean:
  12, :63. part: card_allowed applies directly. gate_mean is
  instantiated at the old Alt131 CT table and would need
  re-instantiation.
No Lean found: first-good on offP/tryP/restUP (Alias29SrSpec
299-332 has only defs), zero-start/predecessor laws, release, owner
search, the unexamined event.

== Bytes ==
- s2.1 Place -> profile map | Stores.profileNumber |
  SignHistoryAttached.lean:82. exact definition:
  [c>=960]+2[r>=312]. Stores.decoded (:153) proves the signer stores
  it at 0x1900. That is the signer side, not the verifier's 4392.
- s2.2 position word lf0+2^9..+2^28 | Stores.packCoords |
  SignHistoryAttached.lean:72. part: signer side.
- (3) converse slot inverse | Wire.recover_pathField |
  Wire2752Sig.lean:234. part, wrong direction. No lemma
  pathQuotient m (recover m Q x) = Q exists.
- descRead machine reads | PathUnpack.pack_path_low,
  sibling_path_low | Wire2752PathDigit.lean:35,55. part: the file
  itself says the image's unpack is a different loop.

== UpperTrace ==
- (5) pk = pkSumOf p* + 5(z mod M), incl. no-wrap |
  Pk.pkRootOf_nat | Alias29PkValues.lean:11. exact. The note
  derives it by hand.
- cursor reaches 0x5480 | Verifier.profiles |
  VerifierImageData.lean:93. part: lengths only, not the step.
- two shifts + 2*1024, kind 1 -> 9 | LeafDispatch.Packet.header |
  VerificationLeafPacket.lean:54. part: head lacks the n*2^33 nonce.
No Lean found: the x24 three-bit shift, the six endpoint loads, rho,
the inline merge.

== RingTrace ==
- (1) vs (2) distinct | Wire.separate | Uniform2754CallsAddress.
  lean:98. exact for that pair, but still only row<2/site<256/deg<8.
- cross-class distinctness | PacketClassifier.classifyWords +
  classify_* | Uniform2752PacketClassifier.lean:67,123-298. part:
  tag-231 rows>=2 fall to .other; kinds 5/6 have no lemma.
- (3)/(4) header packing | PathMerge.circuit_header |
  PathMergeCode.lean:59. part: packing, not injectivity.
Still not found: the wider Ring.unique.
== Machine ==
- (4) J <= 2^40 half of the length split | Compiler.within |
  Uniform2754TransportBottomDriverCut.lean:15. exact, generic pg:
  a true meter => WithinLifetime.
- J <= S step | Compiler.replay_length |
  Uniform2754TransportBottomDriverUnderCap.lean:37. exact, given
  the `low` hypothesis.
- restriction at LIFETIME | Compiler.limited_exact | same file
  DriverCut:24. part (the Q-2 side is the cited under_exact).
- (3) loop half of the call list | Uniform2752.Loop.calls_loop |
  Uniform2752TraceImage.lean:188. part: the loop list = Counter.
  trace. The entry prefix and the interpreter induction stay open.
- CAUTION, templates only: KeyFloor.three (Alias29ColumnKeygen:10,
  3 <= calls of keygen, no KeyEvidence), split_all
  (Alias29ColumnFull:15) and adaptive (Alias29ColumnAdaptive:32,
  one key-independent coin law) are all stated for
  `machinePrograms candidate`. `candidate` (Alias29Images.lean:218)
  is the 2,755-byte submission, NOT 2,752. Likewise
  Images.Kept.low (Uniform2754ImagesKeptEvaluate:18) is for the
  2,754 programs.
No Lean found: the disintegration step, the Asked.calls length, the
general-test trial.

== Trial ==
- (1) line 2, the 84 mean cells | fullTable (Alias29FullBundle:31),
  checkedMean (Alias29LiteralBridge:12), meanLiteral <= 28404/10^6
  (Alias29CostLiteral:99), tableFirst (Alias29ContactsFirstAll:49),
  mean_point2752 (Uniform2752FinalPPinnedBounds:44). part, likely
  significant: a kernel-checked table discharges line 2 except a
  numeric bound on tableCost repairRate (the note's M1). The note
  cites only tableLinear and high_point2752.
- the high split | Alias29Balance.coreSplit (:17) | cited in
  ReceiptSum, not in Trial. This is a cross-reference gap only.
No Lean found: the excess cells, the merge argument, and the 2^25
sample or 2^-272 lemma.

== Adjusted ==
No new usable find. KeyFloor.three would give Network.Valid.floor,
but only for the 2,755 image (see the caution above).
No Lean found for `valid`, the linearity step, R_k, (6) or (7).

== Selection / UpperInputs / LowerInputs (all model level) ==
- Sel success prob. | Uniform2752.CountScreen.search_bound |
  Uniform2752Search.lean:100. part: independent-draw model.
- Sel screened-judge link | SearchJudge.search_link_judgeAll (+
  decoderLink, rankLink) | Uniform2752SearchJudge.lean:86. part:
  needs LoopModel. UpperInputs cites judgeAll but not this.
- Sel matching the screened loop | Loop2752.fullUP2752_offers,
  skipBudget | Uniform2752Loop2752.lean:51,39. part: per the file,
  no image statement runs fullUP2752.
- Sel offer counts | SignerShapes.mTop2752 |
  Uniform2752SignerShapes.lean:24. exact numbers 898520/1090041/
  1328199/1/722181.
- Sel unique source | Match.mem_luv, sel_luv_nodup |
  Alias29PortSignerScan.lean:119,132. part: list model.
- Sel owner-tree failure / cost | Calls.failure_le
  (Uniform2754CallsSearch:87), Calls.transfer (:53), walk_hit
  (Uniform2754CallsOffers:40). part: 2,754 owner model.
- UI owner stability (table keys) | Wire.Opening.ownerStable |
  Uniform2754ImagesOwnerTrace.lean:18. part: root keys only.
- LI formula (2) | Opening.leafTraceLen |
  Uniform2754ImagesCacheRead.lean:24. Likely exact: length = under w
  t. I did not prove extensions = l(t)+r(t).
- LI s5 forward step | Opening.disclose | ImagesOpen.lean:20. part:
  assumes intact.
No Lean found: never-made requests, upper input release (the
release* lemmas are lower-chain), descent/first-use (CallsRenew.
before/same might be pieces; unconfirmed).

Not verified: any build or axiom check; that each "exact" is used
with matching hypotheses downstream; namespace resolution of
`image`. Search was by name pattern, so differently named
declarations could have been missed.
```
