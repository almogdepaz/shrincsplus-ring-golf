# Owner menu chain

The signer calls the `chain` label in
[`generators/sign_image_2752.py`](../generators/sign_image_2752.py)
for an uncached quarter or half. The namespace
`Alias29.U2752.Signer.MenuChain` uses one fixed `Hash` function for every
request, so repetitions receive the same answer.

[`MenuChainSpec2752`](../src/MenuChainSpec2752.lean) defines the entry
conditions in `Ready`. The two input pointers name aligned 24-byte
spans. The destination is an aligned 64-byte span above the request
and reply scratch. The caller supplies a position header, an even
return link, a base serial with room for seven increments of 256, a
nonce in the upper half of x24 and a desired degree from 0 to 7.

The model `spec` constructs a two-record packet at degree 7 with the
nonce. It then hashes the previous output with a zero right input at
degrees 6 through 0, leaving the nonce out of these serials. Each
reply yields a three-word value from the low 121 bits and the third
word reduced modulo 131. The first projection is the final value and
the second is the value selected at the caller's degree.

`Done` describes the returned state. The destination holds the final
value at offset 0 and the selected mark at offset 24. The link word
at offset 48 is preserved and the ready flag at offset 56 becomes 131.
