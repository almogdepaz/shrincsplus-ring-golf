# Lower tree calls to HT1, HT2 and HT3

The index in `Alias29.U2752.Signer.Scan.Stores.UpperOffer` is the target
level from `SignOfferUpperCode`. Each row below identifies the caller
in `generators/ht3_image_2752.py::_offer` and its callback in
`generators/sign_image_2752.py::offer`.

| Target | Offer | Packet | Gate | After callback | Return | Seek | Right output |
| --- | --- | --- | --- | --- | --- | --- | --- |
| HT1 | `0x3d20` | `0x2648` | `0x2690` | `0x3d78` | `0x1f74` | `0x3954` | `0x3c34` |
| HT2 | `0x4834` | `0x2c10` | `0x2c58` | `0x488c` | `0x1e10` | `0x4428` | `0x4748` |
| HT3 | `0x5338` | `0x316c` | `0x31b4` | `0x5390` | `0x1c88` | `0x4f2c` | `0x524c` |

`SignUpperOfferCode` checks each 58-word caller slice. The budget,
spill and return blocks follow the owner offer proof. Here the three
call sites contain different callback addresses and two different
relative jumps back to seek. The control block starts at `0xb2000`.

* `exhausted` assumes the control pointer in x3, the return address in
  the first control word and a zero 32-bit count at offset 16. It takes
  five instructions, leaves memory unchanged and returns zero.
* With a positive count, `submit` takes 22 instructions. It saves eleven
  registers, debits the count and passes the two children in x12, x13,
  x15 and x16. Both pointers x17 and x18 must be eight-byte aligned
  with a 32-byte record in `[0xc0000, 0x1000000)`.
* `through_hash` also assumes x2 is `0x18d0`. It reaches the gate after
  40 instructions, charging 169 cycles and one block for any fixed
  oracle. The input specifies both header words, the two child pairs
  and two zero words. The postcondition `Answered` records all four
  answer words. Writes are confined to `[0xb2010, 0xb2070)` and
  `[0x4000, 0x4060)`.
* `Callback.returned` links that state to the return PC given x2, x10
  and callback memory preservation outside the 22-digit buffer and
  refusal counter. `Callback.resolve` then executes at most 25 ordinary
  instructions for status 0, 1 or 4. It checks the remaining count on
  a decline, restores the hash ports on resumption, handles the twin
  veto and reloads both children when selected. It restores the full
  snapshot on every exit. Only resumption writes the position at
  `0x2008`.

The gate, digit decode and screen between `Answered` and the callback
return are separate proofs. These local results also assume the entry
registers, pair bounds and saved return link at their stated boundaries.
