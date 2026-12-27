# The owner offer and the path fields at HALT

[SignPathSelected](../src/SignPathSelected.lean) proves
`Attached.Route.Records.selected`. Start at the count test of a
nonempty owner offer whose actual HASH reply is selected without a
veto. For each of the four decoded profiles, execution ends in
success using one compression and at most
`676 * ownerHeight + 93283` cycles. Reading 2752 bytes starting at
address 80 gives the packed signature. Unpacking those same bytes
under the decoded profile recovers it.

Each of the 36 path positions has a witness consisting of two
sibling words and its `Wire.pathField` value. For the first four
walks the words are read at the corresponding traversal inputs
saved by the [paid route](SignerPathGaps.md). For the owner walk
they are read before issuing the offer.

## How the input is recovered

* [SignPathCallback](../src/SignPathCallback.lean) proves that every
  owner callback outcome preserves the path area, the profile,
  cursor, height, index and modulus table. Only sibling words
  disjoint from the count and register save area are retained.
* [SignPathPointers](../src/SignPathPointers.lean) obtains the owner
  pairs from x17, x18 and the two child pointers in each selected
  record. It proves the trail and sibling separation from the
  bounds on those pointers.
* [SignPathSelectors](../src/SignPathSelectors.lean) obtains the two
  opening selectors from byte four of ring metadata records 0 and 1.
  The later cap and digit stores preserve the masked bit. The
  resulting `Header` also carries the path table. It survives each
  menu call with its fixed memory frame and every owner callback.
* [SignPathOwner](../src/SignPathOwner.lean) connects the earlier
  strips to the [typed owner walk](../src/SignOwnerWalk.lean).
  The callback preserves all the sibling witnesses used by the
  subsequent opening and packer.

## Remaining premises

The records and header must reach the offer from owner search.
The offer requires the current call state, count and table data,
and the top pair. Child links in the owner tree must be valid list
pointers, and the half and quarter links must address aligned menu
records. The path sibling values must be below `131 * 2^120` and
the third words must be zero at the live scan. The typed head must
agree with the 144 non-path values computed from pre-offer memory
and the winning reply. The result is conditional on a selected
offer and makes no claim that a search finds one.
