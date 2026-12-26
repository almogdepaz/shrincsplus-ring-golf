# From HT3 answer limbs to the first chain mark

[`LeafToMark2752.lean`](../src/LeafToMark2752.lean) checks the section of
[`leaves(3)`](../generators/ht3_image_2752.py) from the `coefficient` label
to the `mark` label. The proof starts after the group PRF calls and stops
before any mark store or chain HASH. See also the
[hypertree calling convention](HypertreeImage2752.md).

`Alias29.U2752.LeafPoly.run` gives a `Steps` execution of the submitted image.
Its Boolean parameter is false for key generation and true for signing.

| Label | Keygen PC | Signer PC |
|---|---|---|
| coefficient | 6140 | 24252 |
| leaf | 6204 | 24316 |
| chain | 6212 | 24356 |
| mark | 6324 | 24468 |
| madd | 6768 | 24932 |

## Entry and exit

For `n` answer limbs and `k` coefficients, `run` takes bounds
`1 ≤ n ≤ 104` and `1 ≤ k ≤ 25` and the following `Entry` facts.

* The PC is at `coefficient`, x10 is `0x2000`, x12 is `0x4000 + 4*n`,
  x29 is `0x4000`, x8 is `0x5000` and x30 is `k`.
* The multiplier x19 is 2³², x17 and x18 are zero and x26 is 131.

Answer memory can be arbitrary. `Exit.first_mark` gives the three words
x13–x15 as a reverse Horner evaluation at `22*x27 + 1` over the output
of the coefficient passes. It also gives step zero, final step 41 and
the first header. The packet's four padding words are zero. In the signer,
`Exit.ptrs` gives the low and high mark pointers for the current leaf.

The execution preserves memory outside `[0x4000, 0x41a0)` for answers,
`[0x5000, 0x5258)` for coefficients and `[0x2020, 0x2040)` for padding.
It preserves x1–x5, x7, x10, x11, x26 and x27. The proof also gives a
separate `chain_run` for a later chain starting at the `chain` label.

## Costs and proof boundaries

`group_costs` checks the following totals up to the first mark. Each
256-bit answer contributes eight 32-bit limbs. A group of size `g`
uses `g+1` answers and `2*g+1` coefficients.

| Group | Limbs | Coefficients | Keygen instructions | Keygen cycles | Signer instructions | Signer cycles |
|---|---|---|---|---|---|---|
| 12 leaves | 104 | 25 | 118,425 | 173,553 | 118,433 | 173,564 |
| Final 4 leaves | 40 | 9 | 16,729 | 24,481 | 16,737 | 24,492 |

* [Code placement](../src/LeafPolyCode2752.lean) checks both images.
  [Multiply-add](../src/LeafMadd2752.lean) proves the RV64 word
  operations, both correction paths and the return through x31. Both
  paths use 40 instructions and 61 cycles.
  [Call sites](../src/LeafPolyCall2752.lean) add one JAL.
* [Limb iteration](../src/LeafLimb2752.lean) proves the decreasing
  LWU and SW walk, including in-place quotient updates. Each limb costs
  45 instructions and 66 cycles. [Coefficient conversion](../src/LeafCoefficients2752.lean)
  adds ten instructions and ten cycles per pass, including the three stores.
* [Horner iteration](../src/LeafHorner2752.lean) reads the triples
  backwards, using 46 instructions and 67 cycles per coefficient.
  [Chain setup](../src/LeafChain2752.lean) adds 22 instructions and
  25 cycles. The transfer to the first chain adds 3 instructions and
  3 cycles in keygen, or 11 instructions and 14 cycles in signing.

The result is an exact recurrence on machine words. Identifying its
multiply-add with natural division and remainder modulo `P_F`, and hence
with the abstract leaf polynomial, remains a separate arithmetic proof.
