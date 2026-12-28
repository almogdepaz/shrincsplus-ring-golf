# Half charge for the encoded near helper

At j=27, b=28, retain the [near image](ThreeGridChanges.md) and all physical paths. Put M=massAt 28 on its encoded support. The guide currently uses an ordinary gone account at 28 with fee M/512. Use instead a marked account whose Visit has block 24, slot 3, grade zero and date 27, with parameter M/2. Its active tariff is **M/1024**. This proposal is a paper change to the book.

The [validity test](../../src/Uniform2754ChainRepairPhysicalAccount.lean) requires the date to be past and the [Stored obligations](../../src/Uniform2754ChainRepairPhysicalStored.lean) on every subset. It does not require a physical mark at that date. We prove Stored directly. The Visit does not create a new record or change any observed flag. Keep the near label identified by role for both lane exclusions and replace the account in both the guide and the grid fee. The new choice depends only on the same head and support.

## One step later

Fix a target and orient its bit at 27 to zero by reflection. At 28 the encoded helper has relative site one and its next bit is forced to zero. At 29 it is at one common site with relative difference one or two. Its sparse bound there is M/2. Indeed for a prescribed suffix at 29 prepend the known forced bit to recover the suffix at 28. Peak multiplicity cannot increase and the rate denominator doubles. The same bound holds for every subset.

Thus [Depart](../../src/Uniform2754ChainRepairDepart.lean) holds at 29 with this parameter. Use it as an auxiliary fact only. An ordinary gone account at 29 would fail the date condition at 28. The sparse bound gives the cardinality bound for Merged.endCost. At 36 the difference is positive and at most 511, so [Depart.input](../../src/Uniform2754ChainRepairReleased.lean) supplies Window.idle with the two required tariffs. The sleep condition has false antecedent at date 27.

## Later sites

In coordinates relative to the target at 28 transported by r doublings, the helper is in [2ʳ,2ʳ⁺¹−1], and the target in [0,2ʳ−1]. For r≤9 no center or alias occurs. A marker with date k>27 and generation q landing at 28+r has q≤r−1. Put n=2^q and let H be the transported target prefix before the bit at k, a multiple of 2n between zero and 2ʳ−2n. For 0≤x<n the two [orientations](../../src/Alias29Geometry.lean) give

    H + 2n − 1 − 1024 − x     or     H + 1024 + x     modulo 2049.

The first expression is between −1023 and −513, and the second between 1024 and 1535. Both miss the helper interval. This also handles k=28, before the auxiliary departure. Run `python3 -I -B docs/reduction/scripts/three_grid_near_credit.py` for the finite checks.

Consequently every laterSite or terminal obligation has t≥38. Use [Depart.atSite](../../src/Uniform2754ChainRepairLater.lean) from 29 to get M/1024 on each common-destination subset. For Merged.next and Window.carry use this same result to construct the next Club on each group as in Depart.nextMark. Its one-site subsets have a laterSite by the proper offset of their next mark. This covers the date 28 case as well. For Stored.later the date satisfies t≥40. The rate from 29 at gap at least eleven is at most 1/2048. Thus the bound is M/4096, enough for the discounted M/3072.

All arguments restrict to arbitrary subsets, giving readiness. The idle opening debit remains cardinality. The near coefficient relative to the existing idle factor becomes 2^g/512 instead of 2^(g+1)/512, where g is the near generation.
