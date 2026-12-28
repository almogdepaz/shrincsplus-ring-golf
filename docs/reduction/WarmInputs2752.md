# Numerical inputs to the joint warm and terminal bound

This is the input list for [WarmCharge2752](WarmCharge2752.md).
Amounts are billionths of a µG. Use the repaired sources at 1ecf9bd5
with the three bridges in that note. In the table, expand module names
under src with the following prefixes, replacing q,m,k by decimal
indices. W means Uniform2754ChainWarmProof, H means W followed by
TraceLagHorner, A(q) means H followed by AnyQq, and J means
Uniform2754ChainRadiusProofJointShift. For example A(28)Cash15 is
Uniform2754ChainWarmProofTraceLagHornerAnyQ28Cash15. Script names
without a path take the prefix scripts/Uniform2754WorkerThree and
the extension .py unless stated otherwise.

A theorem name specifies the intended check at the repaired definitions.
The existence of its declaration does not certify that it builds.
A replay in the terminal rows is a paper calculation. The tight
terminal numbers still need kernel certificates.

| Input | Required bound or check | Module or replay discharging the input |
|---|---|---|
| No-ticket comparison | 4/2048 on the changed releases, including the signed frontier | Uniform2754ChainRimWarmCore.basic and Uniform2754ChainRimWarm.basicLaw, then Uniform2754ChainRimWarmSelected, Temperature.selected. Warm checks release and age arithmetic. |
| Signed replay | Agreement through c+j ≤ 28 for c < 6 | Uniform2754ChainRimAccepted.warmReplay via Uniform2754WarmReplayChecked. Generate the proposed grid and residue inputs using generators/Uniform2754WarmDigits.py and the manifests in generators/warm. |
| Direct q=3 | 147,525 | WQ3Start.billQ3 and WQ3.checkedQ3 → loadThree |
| Direct q=4 | 37,353,309 | WFourEndpoints.billQ4 and WFourPrice.checkedQ4 → loadFour |
| Direct q=5 | 362,714,329 | WFiveTightStart.billQ5 and WFiveTightPrice.checkedQ5 → loadFiveTight |
| Direct q=6 | 670,876,215 | WSixPrice.cost and invoice → loadSix |
| Direct q=7 | 3,953,141,624 | WSevenPackedPrice.cost and invoice → loadSeven |
| Width basis and incoming cohorts, q=8–28 | Three normalized width weights for each q and agreement of supplied income | WTraceLagWidth.widthq, WTraceLagTriq, HMenuQ8Total.suppliedEq and A(q)Frozen.suppliedEq for q ≥ 9. Use generators/Uniform2754WarmStreams.py for streams and generators/Uniform2754WarmCohorts.py for the generated Tri modules at 8–11. |
| Two schedules per owner, q=8–28 | ValidTables at flags 1 and 2 through the cap, including restored cohort equality | HWideBatchq.ready1 and ready2, using HMix.ValidTables. Caps 5,6,7,8,9 on 8, 9–11, 12–16, 17–23, 24–28. |
| Packed bands, q=8–28 | totalBand < 2^1472 on all 710,730 test positions | HMenuQ8Safe.safe1 and HMenuQ8AllSafe.safe2 through safe15 → HMenuQ8Ready.bandsReady. Above 8 use A(q)Bands.safe1 through safe15 → A(q)Load.bandsReady. |
| Menus, q=8 | checkedGroups and Good | HMenuQ8Groups.groupsReady and HMenuQ8Ready.menusReady |
| Menus, q=9–11 | Authorized tariff including the price checks | A(q)Ready.menuOk and pricesOk via menu.permit |
| Menus, q=12–28 | Authorized generated fee for all compact choices | HAnyGeneratedTrial.computedOk, HAnyPrice.deriveOk and HAnyShare.sharedOk |
| Frozen values, q=8 | 15 × 9 = 135 equalities | HMenuQ8Cashm.projectionmKk → HMenuQ8Load.exactTotals |
| Frozen values, q=9–28 | 5,850 equalities with 1 ≤ m ≤ 15 and 0 ≤ k ≤ q | A(q)Cashm.cell{m}k{k}, e.g. A(28)Cash15.cell15k28 → A(q)Load.totals. The [fold](WarmFold2752.md) is an alternative evaluation plan. |
| Final direct comparison, q=8 | 380,841,687 | HMenuQ8Total.loadEightVia and the endPrice comparison in HMenuQ8Load.loadEight |
| Final direct comparison, q=9 | 929,459,554 | HInvoiceNat.entryRate times the frozen sum, HAnySmall.loadVia and A(9)Load.load9 |
| Final direct comparisons, q=10–28 | Each entry of WWarmTail.proposal at q−1, sum 952,579,650,540 | Same entryRate test in every A(q)Load.loadq. FourReceipt.direct_prices compares all 19 right sides with the proposal list. |
| Direct ledger | Grouped 931,674,851,055 plus signed delta 27,239,333,728 | WQ3.groupedTotal, FourReceipt.direct_prices and Uniform2752ChainWarmFour.direct_le_grouped. The first two loads contribute zero. |
| Terminal grid and weights | Same policy, stages and rational scale as the natural deck | JDeck.naturalChecked, JJoined.measuredBound and JLightJoined.joinedBound. MenuGuide.policy_bytes, SixInputs.weight and deck, WalkFees and SixRank supply the replay inputs identified in [Walk §1](Uniform2754WorkerThreeWalk.md). |
| Terminal prefixes through q=19 | Use the published thresholds and six updates | JLightSmallUse3to5, JLightSmallUse6to7, JReplayQ8, JReplayQ9To15 and JReplayQ16 through JReplayQ19 supply flight3 through flight19. SixPrefix.streams and Spill check the carry with separate ceilings from q=9. |
| Terminal prefixes, q=20–28 | Check and ready at the two ceiling thresholds in [LastWalk §1](Uniform2754WorkerThreeLastWalk.md), including 4,050 carry comparisons and fits below 2^192 | SixPrefix.settings and streams, Spill and CheckSize. For Lean use Uniform2754LightFlight, LateFlight.flight and the prefix and fit premises of Uniform2754LightLargeTickets.joined_large_of_charges. The instances remain open. |
| Terminal q=3–9 | 168 stage ceilings, sum 36,608,571 | Walk 3 through 9 on JLightJoined.joined, using the exact rational replay |
| Terminal q=10–12 | 72 stage ceilings, sum 833,798,375 | Walk 10 through 12 with the separate carry ceilings of Spill |
| Terminal q=13–19 | 168 stage ceilings, sum 29,230,677,762 | HighWalk 13 through 19 and its .cpp evaluator with upward rounding, for the published settings |
| Terminal q=20–28 | 216 stage ceilings, sum 73,612,818,956 | HighWalk 20 through 28 and its .cpp evaluator. Here joined equals measured. Supply the large-load checks above, ticket charges and checkedUnits to joined_large_of_charges. |
| Terminal and joint addition | T = 103,713,903,664 and F = 1,062,628,088,447 before the fee | WalkSum.check_logs and [warm_inputs_2752.py](scripts/warm_inputs_2752.py), then Uniform2752ChainWarmFour.four_total_of_delta_at and Uniform2752Receipt.ReceiptCut.small with the single 123,000,000 fee |

The band count is 15 times the sum over q=8,…,28 and k+b ≤ cap(q)
of (k+1)(q+1−k−b). This counts j and p once for the selected owner,
without a factor for v. The 5,985 frozen equalities instead use all
k through q. Both counts exclude internal steps of individual checks.

From the repository root run

    python3 -I -B docs/reduction/scripts/warm_inputs_2752.py

This indexes 6,473 names in 416 modules, checks the band domains and
runs the source and ledger checks. To check the numerical transcripts
append the Walk and HighWalk logs from [FourReceipt](Uniform2754WorkerThreeFourReceipt.md#replay).
This also compares the two exact stdout hashes through load 12 and the
16 reported mantissa/exponent hashes above it with the published notes.
The source index covers selected direct declarations. It is neither
a complete dependency manifest nor a kernel replay.
