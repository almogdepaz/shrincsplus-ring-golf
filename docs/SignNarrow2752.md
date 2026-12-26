# HT3 left-half counts in the signer

[SignNarrow2752.lean](../src/SignNarrow2752.lean) checks the part of
[the startup code](../generators/sign_image_2752.py) from the return
address of the second counts call to the start of the salt seed block.
Both slices are checked by `CodeAt` against `Alias29.U2752.Signer.image`.
The proof uses `symRun_sound` for the setup and one iteration, then
induction on the number of completed stores.

`Alias29.U2752.Signer.Narrow.run` requires only PC 4372. It reaches PC
4436 in exactly 3,589 steps and cycles, comprising seven setup instructions
and 398 passes of nine instructions. `Done` gives the final values of
x3 through x8, preserves every other register, and describes every
doubleword of memory. For each sum `i` from 0 through 397 the word at
`160256 + 8*i` receives the difference of the original words at
`156160 + 8*i` and `147632 + 8*i` modulo 2⁶⁴. All other words agree with
the entry state. In particular, `Done.frame` gives equality outside
`[160256, 163440)`.

The first source is row 11 of the width-43 count table. The second
starts 42 words before row 10. Given `DpInMem s 0x10000 43 397` and
zeroes in those 42 words, `Done.count` identifies the stored natural
number with the sum defining `Uniform2752.StartCounts.cntFirst 42 43 11 i`.
The term for first digit 42 is a summand of the full count, which fits
in 64 bits. This proves the subtraction cannot wrap under those inputs.
`Done.tables` preserves both ordinary count tables. The execution theorem
alone makes no assumption about the incoming table contents.

[SignNarrowFrame2752.lean](../src/SignNarrowFrame2752.lean) applies that
same frame to the scanner. `Done.keeps` protects both saved tokens and
the lookup table. `Done.history` preserves `Bitmap.inv` for any incoming
failure history.
