# The typed owner opening at the end of the ring

[RootWords.execute](../src/VerifierRootWords2752.lean) starts with the
[ordered labels at PC 7260](VerifierRingWalk2752.md) and reaches the
[first path reader at PC 7464](VerifierOwner2752.md). Its only premise
is `RingWalk.AtOwner`. The namespace is `Alias29.U2752.Verifier.RootWords`.

## Children and address

[labels_fit](../src/VerifierRootWordBounds.lean) proves the third word
of each label is below 2. An owner pair always reduces its reply. The
last sibling may have a zero digit and use the saved mark unchanged,
so its bound also uses the decoded mark type. The three limbs combine
as `lo + mid * 2^64 + high * 2^128`. Splitting the resulting 129-bit
value recovers all three limbs.

[matches_root](../src/VerifierRootWordInputs.lean) constructs a
`Uniform2754.Calls.Wire.Root` from the two labels in their calculated
order. The digest gives the 48-bit position and the six-bit owner.
The metadata preserved through the walk proves that the values at
4320 and 4368 are exactly these fields.

## Request and path state

`prepare` reaches the ECALL at 7376. It identifies all eight words in
memory and the actual query using `OwnerRoot.Request.typed`.
[packet_value](../src/VerifierRootWordPacket.lean) shows that the
little-endian 512-bit request is exactly `Root.packet`. Word 0 holds
kind 5 and both high bits, word 1 holds the position and owner, words
2–5 hold the low 128 bits of each child, and words 6–7 are zero.

`execute` uses the answer to this typed request under the same fixed
HASH function. `AtPath.reduced` identifies x21 and x20 with the low
120 answer bits plus the third answer word modulo 131 shifted left by
120. `AtPath` retains the route, path registers, row data, input,
rank bank, original metadata and all decoded fields and moduli.

The segment takes 51 instructions, 53 ordinary cycles and one HASH.
The exact continuation charge is 183 cycles for any remaining fuel.
Reading the first path slot at `0x5000` is the next segment.
