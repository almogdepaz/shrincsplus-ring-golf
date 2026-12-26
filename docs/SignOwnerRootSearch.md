# Second-pass owner root search

`Stores.OwnerOffer.Batch.search` executes from combine or a resumed
right cursor to the first offer or to the miss label. It covers all
three owner heights. The run uses zero HASH blocks and preserves x2,
x3 and every memory word, including the caller’s link and offer counter.

## List and cursor assumptions

`SignOwnerRootData` uses the actual x4 and x6 root address 0x101040 and
the two child descriptors beginning at 0x101080. `Start` supplies the
root link and the OUT and USED ranges read from those descriptors.
Each range must consist of aligned four-byte pointers in memory above
the frames, with every pointer naming a valid owner entry. The range
can be empty. The caller must establish these conditions when forming
the root lists.

A `Cursor` carries three ranges. The first contains the current and
later left slots. The second is the full right list. The third runs from
x31 to the same end address. The scan initializes x31 at the first right
slot and advances by four bytes per comparison. `Candidate.resume`
restores the cursor after a callback using the saved registers and the
memory preserved by the callback. No additional assumption about list
contents is needed on a retry.

## Executed cases

`SignOwnerRootRows` applies the shared combine instructions at the
installed owner PCs. Each comparison advances x31 before testing the
two labels. Different labels continue immediately. Equal labels run
the old-pair test. Only a pair reaching the offer needs a callback.
At the end of a right list x29 advances and the next right scan restarts.
Exhausting the left list executes the root filter branch to the miss PC.

`SignOwnerRootSearch` bounds a search from combine by
`(23*r + 6)*l + 6` ordinary instructions for left and right lengths
`l` and `r`. A resumed search has an upper bound of
`23*k + (23*r + 6)*l + 6` for `k` right slots still to visit and
`l` further whole left rows. These bounds cover search up to the
next offer or miss. The corresponding callback or miss return runs
separately in `SignOwnerOfferRun`.

## Offers and return

`SignOwnerRootProgress` adds `Control`, which supplies the HT0 count
table, x2, x3 and the owner return link. `Batch.progress` combines
the search with the actual miss, empty-counter or paid offer path.
The paid case keeps the intermediate candidate and its callback answer
available. `Progress.next` yields either a return status or the exact
inputs for another search, with a positive remaining counter in the
latter case.

`Batch.finish` iterates to the saved owner return address using the
32-bit counter as its termination measure. The number of query blocks
plus the remaining count equals the original count. Memory outside the
callback work areas and packet position is preserved. The result stops
at the owner return, before handling retry or opening at the caller.
