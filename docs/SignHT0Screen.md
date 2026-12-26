# HT0 offer screen and return

[SignHT0Screen](../src/SignHT0Screen.lean) checks the final part of
the HT0 offer in the [2,752-byte signer](../generators/sign_image_2752.py).
The namespace is `Alias29.U2752.Signer.HT0Screen`.
`run` starts at `0x229c`, after the second half has returned. It assumes
x2 equals `0x18d0` and x31 is even. It restores x1 from x31, preserves x2
and ends at the address originally in x31. The 21 doublewords at
`0x42000` can have arbitrary contents.

`starts` proves the exact count of digits below 53. The first test
requires at least 19 of 21. For digits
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

## Agreement with the count screen

[SignHT0Screened](../src/SignHT0Screened.lean) proves `passed_iff`.
For a valid word in `Uniform2752.CountScreen.layer 0` matching the
21 digits in memory, the two machine tests together are equivalent to
the row's `Screened` predicate. `Done.accepted` states this directly
as a test of the returned x10 against 1. Validity includes both the
per-digit bound of 54 and the sum of 435.

`count_eq` shows that the count below 53 and the number of zero
starts sum to 21. For each visited bit, `mask_iff` uses the first
one-based visit threshold in the concrete row. The thresholds for
bits 0 through 8 agree with the row's `cap` function. Higher bits
are unreachable. Thus the final mask equals 511 exactly when the
word covers every required pair.

The earlier gate and unranking must supply the valid word and
matching digits. The caller's reaction to x10 is also separate.
