# Reading a 32-byte verifier path record

[VerifierSibling2752](../src/VerifierSibling2752.lean) proves one
execution of [`Verifier.sibling`](../src/VerifierImagePath.lean) in
the 2,752-byte verifier. The namespace is
`Alias29.U2752.Verifier.Sibling`. [`Site.code`](../src/VerifierSiblingCode.lean)
locates the same 57 instruction words at four PCs.

| Site | Reader PC | Next PC on success |
|---|---:|---:|
| Repeating owner edge | 7464 | 7692 |
| Owner handoff | 7896 | 8124 |
| Repeating hypertree edge | 11264 | 11492 |
| Hypertree handoff | 11704 | 11932 |

## Inputs

[`Entry s k i q`](../src/VerifierSiblingFields.lean) requires x24
to point to slot `i` of the 36 path records at `0x5000 + 32*i`. For
profile `k` let `m = Wire.pathMod k i`. The record's three little-endian
words must encode `q < 2^104 * pathRadix m`. The fourth word must hold
`m`. The bound implies that the third word is zero, so the two loads
of the quotient suffice. The current child `x` comes from x20 and x21,
low limb first. No range assumption is needed on these registers.

`Entry.of_record` accepts the field and modulus equalities from
[`Combine.Done.path_field`](VerifierCombine2752.md) for a preserved
record. It identifies wire field `144 + i` with `sig.path i` and obtains
the bound from the field type.

## Decoding and rejection

* For a power of two, including 1, the reader computes
  `m*q + x % m`. This always fits below `131 * 2^120`.
* Otherwise, [the divider](../src/VerifierSiblingWords.lean) recovers
  `q / 131` and `q % 131` using the high limb and two 32-bit halves
  of the low limb. The residue uses only the low 120 bits of `x`.
  Let `b = m * (q / 131) + (x % 2^120) % m`. If `b < 2^120` the
  result is `b + (q % 131) * 2^120`. Otherwise the machine halts with
  status 1 at the reader PC plus 180. The checked example
  `split_cutoff` shows why the test must precede the insertion.

`Entry.advance` returns the two limbs in x6 and x7, proves agreement
with [`Verifier.recover`](../src/VerifierPathDigits.lean) and the strict
node bound, and reaches the actual `orderPair` code. `roundtrip` proves that the
[`Wire.pathField`](../src/Wire2752Sig.lean) of a sibling below the
node radix passes this test and restores both limbs whenever the two
low 120-bit values have equal residues modulo `m`.

## Costs and scope

| Route | Instructions | Ordinary cycles | HASH blocks |
|---|---:|---:|---:|
| Masked | 15 | 24 | 0 |
| Split and insert | 46 | 91 | 0 |
| Split and reject, including HALT | 46 | 91 | 0 |

`Entry.halt` gives the exact failing execution. All paths advance x24
by 32, leave memory unchanged, and preserve every register outside
x5 through x12 and x24. `Entry.segment` supplies a zero-block segment
for either outcome, including fuel cutoffs.

The caller must reach a site with the right profile, pointer, record
and current child. The continuing proof stops before ordering the
children. The enclosing loops, the subsequent merge or draw, the leaf
siblings and the [final HT3 edge](VerifierTop2752.md) are outside this
segment. The [relocatable proofs](../src/VerifierSiblingPaths.lean)
take a `CodeAt` premise for the reader. At the four PCs above, the image
theorems discharge this premise.
