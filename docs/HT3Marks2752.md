# HT3 retained marks in the 2,752-byte signer

[HT3Marks.run](../src/HT3Marks2752.lean) verifies one complete leaf of
the signer image from PC 24316 through the leaf dispatch. It applies to
every valid position in each group, including the four-leaf final group.
The namespace is `Alias29.U2752.Signer.HT3Marks`.

## Inputs and result

The theorem takes [LeafAll.Entry](../src/LeafAllRun.lean), a valid
within-group offset `j`, tree word zero at `0x2008` and the coefficient
words at `0x5000`. The [coefficient relation](../src/LeafValues2752.lean)
says those words hold the digits of a number `X` in base `P_F`. There
are 25 coefficients in a full group and 9 in the last group.

For an arbitrary fixed hash, `Built` gives the existing instruction and
cycle counts `leafSteps` and `leafCycles` with **923 one-block HASH
calls**. It keeps the machine outcome and the retained-store trace.
With `f = 12*g+j` and `n = LeafAll.digits g`, the ideal leaf is
`Top.leafMarks f (coefsOf n X)` evaluated with that same hash.

* `Built.bank` gives [HT3Disclose.Loaded](../src/HT3DiscloseBank.lean)
  for all 945 marks of this leaf, including every initial value and
  endpoint. The low words start at `0x830000`. Bit 128 is stored in a
  32-bit slot starting at `0xe40000`.
* `Built.triple` gives the [exported endpoints](../src/HT3MarksExport.lean)
  of chains 19, 20 and 21 at `0x80000 + 72*f`, in `Top.triple` order.
* `Built.disclose` uses [the reveal proof](HT3Disclose2752.md) when
  the selected leaf matches, the 22 selected records have survived and
  the decoded rank is available at the reveal entry. It needs no
  additional assumption about the values live at the earlier stores.

## Proof and scope

[Horner evaluation](../src/HT3MarksStart.lean) establishes the first
node at point `22*(f % 12)+d+1` for chain `d`. The
[selector](../src/HT3MarksRoute.lean) saves the current value before
loading either the [absorbing pair](../src/HT3MarksPair.lean) or using
the existing zero padding. The [packet proof](../src/HT3MarksPacket.lean)
identifies the eight HASH words with `Top.stepQuery`.
[The round](../src/HT3MarksRound.lean) and
[chain induction](../src/HT3MarksChain.lean) identify each mark by
the instruction count in the existing retention trace.
[The 22-chain induction](../src/HT3MarksLeaf.lean) carries all earlier
endpoints into the next chain.

The surrounding signer still needs to establish the coefficient
relation from its PRF answers, connect each leaf to the full cached list
and carry the selected slots through the intervening scan.
