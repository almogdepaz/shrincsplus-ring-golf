# Owner offer with the HT0 callback

`SignHT0Owner` proves `run` and `empty` in
`Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback`.
They cover each of the three owner entry points at `0x7b40`, `0x8324`
and `0x8b88` on the 2,752-byte signing image.

## One remaining offer or more

`run` takes a fixed answer function, the owner's entry PC, x3 at
`0x100000`, the stored return link, x2 at `0x18d0`, a nonzero 32-bit
budget at `0x100010`, valid child pointers and the HT0 count table.
The execution equation holds for any amount of continuation fuel.
It includes exactly one HASH block. The number of executed instructions
does not exceed the cycle bound.

* The owner decrements the budget, saves the registers and makes the
  request `query s` specified from the original state.
* `drawn s a` tests the cutoff and the required carry against the reply
  `a`. On a miss x10 is zero at the callback return.
* On a hit the 21 stored digits are `unrank (layer 0) (index a)`.
  `HalfDecode.decode` discharges both shared decoder calls.
  `HT0Screen.passed_iff` identifies the concrete screen with
  `(layer 0).Screened` on this valid word. A passing word sets the
  callback result to one. A refused word increments the 64-bit refusal
  count at `0x18f8` and returns four when the new count is at least 14.
* The owner then restores the saved register snapshot. A callback four
  propagates. A zero returns zero if the budget ran out, otherwise it
  resumes the search with the hash ports restored. A one can be vetoed
  by twins on the first pass. Without a veto the owner returns one with
  the two original children.

`Done` records the resulting state, memory frame, refusal count and
debit. `Done.table` preserves the count table for later offers.
The cycle bounds include the 169 cycles through HASH and up to 25 cycles
after the callback. A miss costs at most 267 cycles. A hit at left sum
`j` costs at most `3694 + 20*j`, hence at most 12,394.

## Empty budget

`empty` uses only the entry PC, x3, stored return link and zero budget.
It returns zero in five cycles with memory unchanged and no HASH charge.
Neither theorem establishes that the entry conditions hold on a
particular complete signer execution.
