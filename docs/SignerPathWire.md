# Signer path slots

`SignPathCursor` connects the decoder and the cursor checks in
`Alias29.U2752.Signer.Scan.PathWire`. In `owner_words`, the existing
310-step run from 0x13c0, the candidate arguments and the low digest
limb give the actual owner height at 4376 and row at 4368. The other
four rows and the stored profile and initial cursor come from
`Stores.Decoded` via `decoded`.

The following counts exclude the four leaf siblings and the separate
top HT3 sibling. The walks write from the last slot towards the first.

| Profile | HT3 | HT2 | HT1 | HT0 | Owner | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 7 | 8 | 9 | 8 | 4 | 36 |
| 1 | 7 | 8 | 8 | 8 | 5 | 36 |
| 2 | 6 | 8 | 9 | 8 | 5 | 36 |
| 3 | 6 | 8 | 8 | 8 | 6 | 36 |

`top_cursor` and `lower_cursor` specialize the respective output
contracts to the selected row and scheduled starting cursor.
`cursor_iff` proves that the owner output from `ownerStart k` reaches
the opening check's expected pointer exactly when its height is
`owner k`. Under this height, `final_cursor` gives both x22 and the
saved pointer at 0x1908. These statements take the corresponding
walk outputs as inputs. Preservation across intervening calls is a
separate obligation.
