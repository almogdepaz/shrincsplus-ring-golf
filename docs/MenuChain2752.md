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

## Executable path

In `MenuChainCode2752`, `code_at` checks the 79 words beginning at `0x7028`
in the committed signer image. The pair request runs once. The loop at
`0x713c` compares the current serial with the requested one and saves
three words when they agree. A positive degree goes to `0x70d8`, where
the serial decreases by 256 before the next hash. Degree zero leads to
the final stores and return via x1. The target may be degree 7 or 0,
so those two boundary cases exercise the same comparison as the middle
degrees.

The theorem `run` in `MenuChainRun2752` supplies a terminating `Path`.
It consists of ordinary `Steps` and one-block HASH executions on their
actual packets, sequenced at the specified fixed hash. Theorem `piece`
gives the corresponding `PaidSign.Piece` for the caller.

| Part | Instructions | HASH calls | Ordinary cycles |
|---|---:|---:|---:|
| Initial pair, through its reply | 44 | 1 | 46 |
| Seven unary requests and replies | 175 | 7 | 189 |
| Eight comparisons and loop branches | 16 | 0 | 16 |
| Three mark stores | 3 | 0 | 3 |
| Final stores and return | 5 | 0 | 5 |
| Total | 243 | 8 | 259 |

The eight HASH instructions add 1,040 cycles for a total of 1,299.
The memory frame protects all addresses outside the request and reply
scratch and the 64-byte output record. It separately preserves the
header, the packet padding word and the cached quarter links. Establishing
the input addresses, position and requested degree from the menu lookup
belongs to the caller.
