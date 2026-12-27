# Path positions and budgets in the 2,752-byte verifier

[VerifierPathBudget2752](../src/VerifierPathBudget2752.lean) specializes
the [parent loops](VerifierParent2752.md) to the four digest profiles.
The namespace is `Alias29.U2752.Verifier.PathBudget`.

## Which records are read

For profile `k`, let `a = k % 2` and `b = k / 2`. These bits indicate
short HT1 and HT3 paths. [metadata and selected](../src/VerifierPathMetadata.lean)
derive them from the [unpacker entry](VerifierRing2752.md) and the
four component positions. The [control row loads](../src/VerifierPathRows.lean)
read cutoffs 512, 960, 512 and 312 at offset 64 and height limits 8, 9,
8 and 8 at offset 88. `initial` establishes these words in the loaded
image. `Row.keep` transports them across preservation of the row data.

[coverage](../src/VerifierPathGroups.lean) proves that the five groups
concatenate to `List.range 36`. A continuing run uses 32 repeating
edges and four extra records for the next draw. Slot `i` starts at
`0x5000 + 32*i`. The last group goes straight from its loop to the top
edge, which uses field 139 separately.

| Group | First slot | Repeating edges | Ordinary cycles from reader | HASH blocks |
|---|---:|---:|---:|---:|
| Owner | 0 | 3+a+b | 255+73(a+b) | 3+a+b |
| HT0 | 4+a+b | 7 | 617 | 7 |
| HT1 | 12+a+b | 8−a | 824−73a | 8−a |
| HT2 | 21+b | 7 | 684 | 7 |
| HT3 | 29+b | 7−b | 779−73b | 10−b |

[table and totals](../src/VerifierPathBounds.lean) bound each segment
from its repeating reader at PC 7464 or 11264 through the next draw
entry at PC 8188 or through HALT. Across the five segments this gives
3,159 ordinary cycles and 35 blocks, or 7,709 cycles. The bounds allow
both child orders, rejection and fuel cutoffs.

## Entering the loops

* `owner` starts at PC 7464 with the unpacked table, x24 at slot zero,
  x28 zero and x25 one below the saved route count at 4376. It uses
  `RingDigits.AtUnpack` to derive the positive loop length.
* [Draw.save](../src/VerifierPathLink.lean) executes two instructions
  from PC 8188, saving the next group's cursor at 4400. `at_tree`
  requires PC 11008, the draw's x4 and x23, x26 equal to the unpacked
  component position, the two control words and preservation of the
  cursor word and the records in `[0x5000,0x5480)` from PC 8196.
* [Tree.setup](../src/VerifierPathTree.lean) restores x24 and takes
  11 ordinary cycles on a deep path or 14 on a short one.
  [first_steps](../src/VerifierPathFirst.lean) identifies the ordered
  query at PC 11208 and the reduced parent for every reply. This first
  parent costs at most 48 ordinary cycles and one block. `Tree.enter`
  establishes the repeating reader's pointer, bounds and positive
  remaining height at PC 11264.

`Tree.next_draw` and `Tree.terminal` start at PC 11008. The latter
requires field 139, the saved token and the original public key as
in [the terminal parent segment](VerifierParent2752.md). Including
these four tree prefixes and first parents, `profile_costs` gives
the following upper bounds at 130 cycles per HASH block.

| Profile | Ordinary cycles | HASH blocks | Total cycles |
|---|---:|---:|---:|
| 0 | 3,395 | 39 | 8,465 |
| 1 | 3,398 | 39 | 8,468 |
| 2 | 3,398 | 39 | 8,468 |
| 3 | 3,401 | 39 | 8,471 |

These sums cover five disjoint segments. They exclude work before PC
7464 and the intervening [draw, check, chains and leaf](../src/VerifierImageChains.lean)
code, including the separately proved two-instruction save. Connecting
those intervals into one verifier run remains open.

## Exact first parent

[`TreeHead.run`](../src/VerifierTreeHead2752.lean) takes the same
`Tree` at PC 11008 together with
[`TreeHead.Inputs`](../src/VerifierTreeHeadPacket.lean). The latter
identifies the leaf position below 4096 in x26, tree in x27, leaf
node in x20 and x21 and sibling at 4416 and 4424, low limb first.
These are 128-bit children supplied by the preceding layer checks.

On the deep route the order index is the original leaf position.
On the short route the code subtracts half the row cutoff and starts
one level higher. `index_eq` and `index_parity` relate both routes to
[`LeafAnswer.index`](../src/HypertreeLeafAnswer.lean). The low bit
orders the children. [`Order.circuit_words`](../src/VerifierOrder2752.lean)
identifies the one-block request as a kind-2 parent with the current
layer, tree, halved order index, starting height and zero step.

| Route | Leaf parity | Instructions | Ordinary cycles | Total cycles |
|---|---|---:|---:|---:|
| Deep | Even | 56 | 58 | 188 |
| Deep | Odd | 57 | 59 | 189 |
| Short | Even | 59 | 61 | 191 |
| Short | Odd | 60 | 62 | 192 |

For any fixed HASH function, `Unary.Run.execute` gives the exact
charge for every remaining fuel value. At PC 11264, `Done` includes
`AtReader`, the reduced parent, the halved index in x22 and incremented
height in x28. The kind and layer are packed in x26, x27 still holds
the tree and x24 points to the first repeating record. Memory outside
`[4096,4192)` is unchanged.
