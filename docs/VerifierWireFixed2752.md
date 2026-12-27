# Reading the fixed verifier records as wire fields

[VerifierWireFixed2752](../src/VerifierWireFixed2752.lean) interprets the
143 fixed output records of the 2,752-byte verifier. The theorems are
in `Alias29.U2752.Verifier.FixedWire`.

## Dividend after the fixed fields

The salt is field zero and has high radix one. For a signature buffer
`b`, let `stride i` be the product of the first `i` fixed descriptor
radices. The dividend after `i` divisions is
`b.toNat / 256^2549 / stride i`, with both divisions rounded down.

[packed_dividend](../src/VerifierWireDividend.lean) applies to every
prefix length from 0 through 143. For `Wire.pack sig`, this dividend
is exactly the high strip obtained by packing the remaining fields
alone. The proof uses the [stride identities](../src/Wire2752HighStride.lean)
and the [codec's field bounds](../src/Wire2752Read.lean). It also works
when the remaining high digits are all zero.

At the fixed-loop exit, `to_paths` identifies the dividend with the
high strip of the 36 path fields in wire order. For arbitrary bytes
and any chosen profile, `invalid` proves the decoder returns `none`
exactly when this dividend is at least the product of the 36 path
radices. This test concerns the range of the encoding. Signature
verification still requires the subsequent checks.

## Fixed records in machine memory

[Outputs](../src/VerifierWireRecords.lean) requires each slot to hold
the [extraction result](VerifierExtract2752.md) for its descriptor and
running stride, with zero in the fourth word. The slot addresses are
in bytes and advance by 32. `Outputs.keep` carries the results across
any execution preserving the words in `[0x2000, 0x31e0)`.

| Wire fields | First address | Typed values |
| --- | ---: | --- |
| 1 | `0x2000` | Guard |
| 2–132 | `0x2020` | 131 marks |
| 133 | `0x3080` | Last tip |
| 134–137 | `0x30a0` | Four leaf nonces |
| 138 | `0x3120` | Ring nonce |
| 139 | `0x3140` | Top sibling quotient |
| 140–143 | `0x3160` | Four leaf sibling quotients |

For arbitrary input bytes, `value_bound` gives the range set by the
low width and high radix. The third word of each slot is at most one.
The ring nonce is below five. The two words at 12608 and 12616 form
a value of the type used by [the final HT3 step](VerifierTop2752.md).

For a packed signature, `Outputs.fields` identifies each record with
the corresponding member of `Wire.Sig2752`. `Record.words` gives all
three little-endian limbs. `Fields.ring` and `Fields.nonce` read single
words, while `Fields.quotient` and `Fields.sibling` read pairs.
`Outputs.in_range_iff` also gives the typed records for arbitrary
bytes when the remaining dividend fits the selected path profile.

The caller must establish `Outputs` from execution and preserve the
records up to each use. These results do not assume a particular
digest profile or perform the fixed or path loops.
