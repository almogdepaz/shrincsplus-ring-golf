# Repeating layer parents in the 2,752-byte verifier

[PathFold.run](../src/VerifierPathFold2752.lean) identifies the node or
failure computed by the repeating layer reader at PC 11264 for any fixed
HASH function. Success reaches PC 11696. A failed sibling check halts
at PC 11444. The namespace is `Alias29.U2752.Verifier.PathFold`.

## Inputs

* [PathBudget.AtReader](../src/VerifierPathLink.lean) supplies the typed
  signature's path table, the starting slot, the remaining height,
  the control row and the memory preserved since tree entry.
* [NodeAt](../src/VerifierPathFoldStep.lean) records x26 with the kind
  and layer already shifted into place, x27 with the tree identifier,
  x22 with the direction, x28 with the height and x21:x20 with the
  current 128-bit node. The first parent has already been computed.

## Computation

[PathFold.layer](../src/VerifierPathFold2752.lean) selects the first
slot and number of iterations from the [profile](VerifierPathBudget2752.md).
[eval](../src/VerifierPathFoldModel.lean) reads the path field and
modulus from the typed signature at each slot.

The masked branch always continues. For a non-mask modulus `m`, field
`q` and current node `x`, the reader checks
`m * (q / 131) + (x % 2^120) % m < 2^120` before restoring the high
digit. A failed check returns `none` without querying that parent.

A successful read recovers the sibling and orders the children by the
low direction bit. The first query word is the bitwise OR of x26,
the halved direction shifted left 16 and the height shifted left 28.
The tree word and the four child limbs follow, then two zero words.
The evaluator uses these raw machine words, with no extra assumption
about the widths of the address fields. It applies `PathMerge.parent`
to the answer, advances one slot, halves the direction and increments
the height.

## Results and costs

[loop](../src/VerifierPathFoldLoop.lean) proves the correspondence for
any positive count with a [ready reader](../src/VerifierParentRecords.lean).
It uses the existing [parent completion lemmas](../src/VerifierParentLoop.lean)
for the last iteration and for prepending one successful edge.

| Result at a single slot | Instructions | Ordinary cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Masked sibling | 61 or 62 | 72 or 73 | 1 |
| Successful split | 92 or 93 | 139 or 140 | 1 |
| Failed split through HALT | 46 | 91 | 0 |

An odd direction costs one extra instruction and one extra ordinary cycle
on either successful branch. `limits` gives the uniform bounds of 93
instructions and 140 ordinary cycles per scheduled slot, as well as the
profile-specific ordinary bound.

* `success` gives a [Unary.Run](../src/VerifierUnaryReply.lean) with
  exactly `instructions`, `Parent.budget` and one HASH per slot. The
  postcondition contains `Parent.Complete`, the computed node, shifted
  direction, final height, unchanged kind and tree, and the memory
  frame outside `[4096,4192)`.
* `failure` gives fewer HASH blocks than scheduled. `Halt.execute`
  includes the successful prefix and failing ECALL for any additional
  fuel, including zero. `Halt.segment` covers earlier fuel cutoffs too.

Each HASH block adds 130 cycles. Execution before the repeating reader
and the lower-layer or terminal branch after PC 11696 are separate.
