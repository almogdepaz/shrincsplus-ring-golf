# The paid salt at the winning owner callback

The signing image saves the two salt limbs at `0x70000` and
`0x70008` before entering the HT3 walk at `0x1b48`.
[SignSaltPath](../src/SignSaltPath.lean) defines
`Attached.Route.SameSalt d s` as equality of those two words with the
decoded state `d`. `SameSalt.read` applies
[AttachedEntry.salt](../src/SignHistoryAttached.lean) to identify
both limbs with the nonce for that digest. `SaltRecords` combines
these equalities with the existing [path records](SignerPathGaps.md).

## Through the third owner visit

`Attached.Route.to_seek_salt` starts at the paid PC `0x13c0` with
the same live scan, projection support, image data, digest selection
and HT3 links as `to_seek_prior`. Its `SaltCalls` contract asks for a
path frame and the two salt equalities across each selected HT2, HT1
and HT0 tree body. A miss or a stop needs only its ordinary report.

The HT3 walk and lower handoffs preserve the salt through path writes,
mark copies and calls. During the ring copy, row 2 writes the guard
at `0x70018` and 44 sibling records starting at `0x70060`.
[RingRows.to_menu_inputs](../src/SignRingToMenu.lean) and
[Stores.Menu.to_seek_inputs](../src/SignMenuParameters2752.lean)
preserve the salt in addition to the previous storage and path areas.
The earlier `to_menu_path` and `to_seek_path` statements still apply.

[SignSaltMenus](../src/SignSaltMenus.lean) follows the first two
menus, either branch of the parent comparison and the next visit.
`Third.owner_inputs` preserves the salt, path, selectors, decoded
fields, cursor and tables. The third visit can be a return to a
previous owner or a cold visit. `Attached.Route.to_third_salt` in
[SignSaltVisits](../src/SignSaltVisits.lean) supplies the resulting
`SaltRecords` and `PathWire.Header` on the same paid path. Its
allowance is the three tree budgets, the ring price and 148 blocks
for the owner visits. Earlier retries retain the original retry
postcondition.

## From the owner children to the winning offer

`Stores.OwnerOffer.Batch.Prefix.Both.to_salt` accepts a run and
`OwnerInputs` frame for the remaining work between the third return
and the right full handler, plus the usual child layout, control
state and caller link. This intermediate run and frame are still
caller obligations. From the right full handler, the existing
[child and callback execution](SignerOwnerPrefixOutput.md) gives the
remaining frames and actual offer count. Misses and stops preserve
their separate outcomes.

On selection, `Winning` supplies the same salt at the winning offer
and in the completed child lists with the winning pointers installed.
Both states have the same HASH request and the existing conditional
`Outputs` results. For an entry before the final left child,
[SignSaltWinner](../src/SignSaltWinner.lean) also provides
`Batch.Last.to_salt_output` and `Winner.issued`. These proofs cover
the two salt words. The third word of the packer's first triple,
the remaining field bounds and the winning list and menu links are
separate from these equalities.
