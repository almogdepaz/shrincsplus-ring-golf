# HT0 offer screen and return

[SignHT0Screen](../src/SignHT0Screen.lean) checks the final part of
the HT0 offer in the [2,752-byte signer](../generators/sign_image_2752.py).
The namespace is `Alias29.U2752.Signer.HT0Screen`.
`run` starts at `0x229c`, after the second half has returned. It assumes
x2 equals `0x18d0` and x31 is even. It restores x1 from x31, preserves x2
and ends at the address originally in x31. The 21 doublewords at
`0x42000` can have arbitrary contents.

`starts` proves the exact count of
digits below 53. The first test requires at least 19 of 21. For digits
in the intended range from 0 through 53, this allows at most two
zero starts. [SignHT0Rows](../src/SignHT0Rows.lean) uses the final nine
digits, with indices 12 through 20. Each digit selects that many
initial entries of its row, capped by the row length. Entries are bit
numbers in a common mask. The second test requires all nine bits.
The proof verifies the load, threshold branch and bitwise OR
instructions against the machine semantics.

| Path | Returned x10 | Memory effect |
|---|---:|---|
| Both tests pass | 1 | Unchanged |
| Refused and incremented count below 14 | 0 | Increment the word at `0x18f8` |
| Refused and incremented count at least 14 | 4 | Increment the word at `0x18f8` |

The increment is 64-bit addition. `Done.mem` covers every memory word.
`cost` is both the exact instruction count and the exact cycle count.
`cost_le` gives a uniform upper bound of 353. The first test costs
133 instructions including setup. On a pass, the mask reset, row
loads, visited entries and final comparison cost at most 213 more.
Returning success costs two instructions. Refusal costs seven
instructions including the common return at `0x2214` or the stop
return at `0x2640`.

The earlier gate, unranking, and the caller's reaction to x10 are
outside this proof. Relating the concrete row mask to an abstract
coverage predicate also requires a separate argument.
