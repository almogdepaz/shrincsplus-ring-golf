# Lower signer tree requests and offers

`SignRouteTree` proves `run` and `piece` in
`Alias29.U2752.Signer.Scan.Attached.Route.LowerCall`. A request for a
lower tree makes offers to its parent row. A return goes to the first
caller instruction which checks the result in x10.

| Tree requested | Offer row | Request PC | Offer PC | Return PC | Offer limit |
| --- | --- | --- | --- | --- | ---: |
| HT2 | HT3 | `0x4d18` | `0x5338` | `0x1c88` | 1,328,199 |
| HT1 | HT2 | `0x41ec` | `0x4834` | `0x1e10` | 1,090,041 |
| HT0 | HT1 | `0x3748` | `0x3d20` | `0x1f74` | 898,520 |

## From entry through the callback

The prologue saves x1 and the tree index before starting the leaf
builder. On return, the machine installs its frames, sets the packet
ports and counter, and descends from the root to heap index two.
`initialized` reads the low half of the store at `0xb2010`.
`offers_eq` identifies its value with the parent row's limit in
`Uniform2752.CountScreen.data`.

`partners` in `SignRouteOfferRoot` covers a first-pass partner scan at the
root. The proof uses the label comparison loop and the saved cursor.
On the first match, the instruction at `0x3ae0`, `0x45f4` or `0x50f8`
adds 576 bytes to the PC and leaves x17 and x18 in child order. With
`n` partners left, the scan and transfer take at most `4*n + 6`
instructions and cycles. If all labels differ the scan returns to seek.

`act` in `SignRouteOfferStep` covers the miss label, an exhausted counter
and a live offer. A live offer uses one block. Its `RingRows.Run`
includes submission, the ECALL with the fixed answer function, the
draw, any decode and screen, and the caller's register restore and
branch. A decline with remaining budget can resume either pass.
The `Again.atOffer` field records that this transition starts at the
offer PC. At the miss PC this rules out any resume obligation.
`loop` in `SignRouteOfferLoop` proves termination of this iteration by the
strict decrease of the 32-bit counter. The allowance adds at most
the initial offer limit to the leaf and search costs.

## Data and remaining premises

`SignRouteOfferFrame` keeps the retry words, history bitmaps, saved
counters, decoded fields, path cursor, all count words, saved top
records and high image data. `safe_words` accepts the combined support
of the saved path, count tables and menu payload. On selection,
`Trail.picked` transports the child links above the spill area. It
uses the actual unranked word and row geometry to prove the bounds
for the reveal, including width 42 at the first HT3 digit.

`piece` produces the `Route.Report` required by the paid visit. It
takes the table at the original scan and a request retaining its
words. The following execution obligations remain explicit.

* `Leaves` must execute the leaf builder with its own allowance,
  return to the saved PC and preserve the indicated words.
* `Begin` must establish the search invariant from those leaves and
  the installed `LowerFrames.Ready` state.
* `Search` must execute from a seek or resume point to the next
  offer or miss. It must supply valid candidates and a child trail
  for a selectable pair, preserve the counter and caller data, and
  account for search work such as tip and internal pair queries.

The assembly proof for the partner loop is available for discharging
part of `Search`. The full search and leaf builder are still separate
obligations. The caller must cover all three costs in its budget.
