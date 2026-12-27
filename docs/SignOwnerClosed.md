# Selected owner offers through HALT

[SignOwnerSelected](../src/SignOwnerSelected.lean) starts at any of
the three [owner callback sites](SignHT0Owner.md) and checks the
handoff to the [owner return](SignOwnerCodec.md).
The namespace is `Alias29.U2752.Signer.Scan.OwnerFinish`.

* `Offer` specifies the offer PC, control pointer, saved link,
  signer base, nonempty budget, valid pair and HT0 counts.
* `Route` supplies the saved row and cursor, the two initial
  pointers, the path trail and the modulus table. The selected
  interior records are above the save area.
* If the cursor will match, `Records` supplies the selector bits
  and record bounds at the selected tip. The selected half is
  inside the menu below the save area. The tip is above it.

The callback answer must give status one, and the first-pass twin
test must permit selection. `returned` recovers the actual owner
return state after the restore. `ready` derives all 21 digit
bounds from the decoded answer. Neither theorem assumes that the
callback's saved registers or output memory already have their
final values.

[SignOwnerClosed](../src/SignOwnerClosed.lean) proves `dispatch`
through the callback, with the [one-block run](SignOwnerOfferRun.md)
and the evaluated execution equation at the same endpoint.
`selected_tail` starts at that returned state.
`terminal` bounds every prefix of the combined execution, including
a run cut short by fuel. Charging one compression at 130 cycles
gives the following bounds.

| Owner height | Offer PC | Ordinary cycles at most | Total cycles at most |
|---|---|---:|---:|
| 4 | `0x7b40` | 95,857 | 95,987 |
| 5 | `0x8324` | 96,533 | 96,663 |
| 6 | `0x8b88` | 97,209 | 97,339 |

A cursor mismatch and packer rejection both stay within these
bounds. The cycle result requires no typed signature or field
bounds. The earlier owner search and nonselected callbacks are
outside this segment.

## Typed non-path fields before the offer

[SignOwnerWinning](../src/SignOwnerWinning.lean) states `Winning`
entirely in terms of the pre-offer memory, selected owner tip and
actual answer. It reads the 21 HT0 marks from the bank at
`0x800000`, using digits from `decoded` on that answer. Previous
contents of the digit buffer are irrelevant.

`Menu` supplements `Records` with the upper bounds on both sibling
records and the selected quarter. As in the
[owner generator](../generators/owner_image_2752.py), their menu
ends before the save area. `changed` identifies every replacement
field, and `unchanged` covers the existing 144 triples through the
callback. Together they give `head_agrees`, the fixed-field
hypothesis of [the path reconstruction](SignOwnerWalk.md).
