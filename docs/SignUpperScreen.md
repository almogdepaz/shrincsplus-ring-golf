# Upper-layer offer screens

[SignUpperScreen](../src/SignUpperScreen.lean) proves `run` in
`Alias29.U2752.Signer.UpperScreen`. It starts when the second half
of unranking has returned, with x2 at `0x18d0` and the even callback
return address in x31. The proof accepts arbitrary digit memory.
[SignUpperScreenCode](../src/SignUpperScreenCode.lean) checks the
actual instructions against the [signer](../generators/sign_image_2752.py).

| Layer | Entry PC | Digits | First test cost | Pair table cost bound | Full cost bound |
|---|---|---:|---:|---:|---:|
| HT1 | `0x27f8` | 22 | 139 | 237 | 386 |
| HT2 | `0x2dc0` | 21 | 133 | 210 | 353 |
| HT3 | `0x3324` | 22 | 205 | 237 | 452 |

`cost` gives both the exact instruction count and the exact cycle
count. `cost_le` bounds it by `budget`. In addition to the two table
columns, the full path can spend three instructions to reset and
compare the mask and seven to record and return a refusal.

## Conditions and effects

The first test counts digits at `0x42000` strictly below 42 for HT1
and HT3 or 53 for HT2. For HT3 the first digit is incremented before
comparison using 64-bit addition, implementing the narrower first
chain for valid digits. At most two digits may miss this test.

When the count passes, the last nine digits determine visits.
[SignHT0Rows](../src/SignHT0Rows.lean) shares the actual load,
threshold, skip, and OR proofs for all four layers. The nine loads
start at digit 12 for HT0 and HT2 or digit 13 for HT1 and HT3.
Each digit selects an initial segment of its row. HT1 and HT3
require all ten bits of `longRows`. HT2 uses the nine-bit HT0 table.

`Done` gives the return PC and restored x1 equal to the incoming x31,
x2 preserved, and an equality for every memory word. On acceptance x10
is 1 and memory is unchanged. On refusal only the word at `0x18f8`
is incremented. The result is 0 if that new word is below 14 and 4
otherwise. The proof leaves the earlier offer gate, digit generation,
and caller's response to those values separate.

## Agreement with valid words

[SignUpperScreened](../src/SignUpperScreened.lean) proves
`Done.accepted` for each upper layer. If the incoming digits agree
with a valid word for that layer, x10 returns 1 exactly when the
word satisfies the existing `Screened` predicate.

`count_eq` relates the actual comparison count to the number of
starts at zero, including the first HT3 digit. `mask_iff` relates
the machine mask to `Covers`. For each of the nine final chains and
each bit position it checks the first visit threshold against
the model's `cap`. For pairs absent from a chain the threshold
is clipped to that chain's width. All valid digits in the chain
are strictly below that width.
