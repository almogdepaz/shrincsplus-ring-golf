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

## Materialized moduli

`SignPathModuli` proves `dst_eq`, `slot_unique` and `cover`. They
identify the descending destinations with the addresses of fields
144 through 179 and exhaust those fields. With `PathData.Table` in
the state being read, `top_modulus`, `lower_modulus` and
`owner_modulus` give the exact `Wire.pathMod` of each slot. HT3 skips
the first table entry. Both HT3 and HT1 substitute 1 at the final
edge even on short paths. `layout` states each slot's low width and
high radix in `Wire.layout`.

## Values at the owner return

`SignPathEncoding.lean` proves `encoded_field`. For a sibling below
131 × 2¹²⁰ the emitted pair is the low and high words of
`Wire.pathField`. The proof covers whole-label division and the
separate high digit, including the high half of the multiplication
by 131 and the carry when adding that digit.

`SignPathStrip.lean` identifies each sibling in the input to its
routine and proves earlier fields survive the lower and owner paths.
`SignPathWire.lean` collects the five output contracts in `Walk`,
with the loaded table at HT3 and each lower layer and preservation
of already-written words across the four intervening calls.
`Walk.at_slot` needs no size bound. With all selected siblings below
131 × 2¹²⁰, `Walk.fields` gives a path of the dependent type used by
`Wire.Sig2752`, a source sibling for each field, and the two output
words at each field address.

`SignPathTriples.lean` proves `initial_zero` for the third word at
all 36 addresses. `Walk.triples` uses zero third words at the owner
return to identify the full 192-bit triples read by the packer.

## Padding preservation

`HT3.to_ht2_framed` and `Lower.to_reveal_framed` return the original
outputs with the same step and cycle bounds. The extra
`HT3.PathFrame` preserves all words at or above 0x70d80 outside the
72 low and high word positions. The original run and loop theorems
are corollaries with unchanged signatures.

In `SignPathPads.lean`, `owner_frame` gives this property at the
selected owner height from the existing owner frame. Together the
five path frames protect each third word even inside the active
strip. `Walk.triples_from_initial` starts with zero initial memory
and requires equality of those third words up to entry to HT3 and
across the four caller gaps. The theorem `attached` covers the step
from a live scan state to the attached entry. The earlier scan
history and the intervening callers still need their own memory
preservation proofs.
