# Typed fields from bounds before the selected offer

[SignOwnerRanges](../src/SignOwnerRanges.lean) and
[SignOwnerSources](../src/SignOwnerSources.lean) derive the
`OwnerFinish.Winning` input to the [selected callback](SignOwnerClosed.md).
Both are in `Alias29.U2752.Signer.Scan.OwnerFinish`.

* `Ranges.head` takes eight groups of numeric bounds on 144 field
  values and constructs the typed non-path components of
  [the wire signature](../src/Wire2752Sig.lean). `Ranges.values`
  proves the complete ordered list, including all 131 marks.
* `Ranges.of_layout` accepts the equivalent per-position upper
  bounds from the low widths and high radices of `Wire.layout`.
  The first 144 entries work for any profile. In particular the
  guard uses radix 135 and the last tip uses radix 262.
* `Ranges.winning` specializes these bounds to `input`, the values
  read from the offer state after accounting for opening replacements
  and the winning answer.
* `SourceBounds.winning` requires no answer-dependent bound. The
  memory hypotheses are the retained field limits, the two menu
  records' mark limits, a nonce below five with both upper words zero,
  and mark limits over the 21 chains of 54 entries. The proof of
  `winningMark_bank` identifies the bank slot as the complement
  to 53 of each decoded digit.

The pre-offer bounds remain assumptions about the producers of
those words. The [path reconstruction](SignOwnerWalk.md) treats
the 36 profile-dependent path fields separately.
