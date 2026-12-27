# Ordering the verifier's path children

The four sites in [the sibling reader](VerifierSibling2752.md) use the
same 13 words of [`Verifier.orderPair`](../src/VerifierImagePath.lean).
The following proofs in `Alias29.U2752.Verifier.Order` execute those
words and follow each successful path to the next draw or HASH.

| Path | Reader PC | Order PC | After order | Next operation |
|---|---:|---:|---:|---|
| Owner climb | 7464 | 7692 | 7744 | HASH at 7836 |
| Owner handoff | 7896 | 8124 | 8176 | Draw at 8188 |
| Hypertree climb | 11264 | 11492 | 11544 | HASH at 11636 |
| Hypertree handoff | 11704 | 11932 | 11984 | Draw at 8188 |

## Input and order

[`run`](../src/VerifierOrderPair.lean) takes a code placement for
`orderPair`. It uses x20 and x21 as the current node and x6 and x7
as the sibling, low limb first. An even x22 gives the current node
on the left. An odd x22 gives it on the right. The result uses
[`Last.ordered`](../src/VerifierTopSteps.lean) and
[`Keygen.RootPackets.Nodes`](../src/KeygenRootPackets.lean).
The left limbs occupy x12 and x13, the right limbs x15 and x16.
The instructions clear both extra bits in x14 and x17. They leave
memory and registers outside x5 and x12 through x17 unchanged.

[`read`](../src/VerifierOrderRead.lean) takes the reader's
`Sibling.Entry`, a site PC and the `Sibling.Good` check on the input
record and current child. It proves the ordered result using
`Verifier.recover` on those inputs. The reader and ordering together
advance x24 by 32 and preserve all memory and registers outside x5
through x17 and x24. The `roundtrip` specialization uses a wire
sibling below the node radix and equality of the two low 120-bit
residues. It returns the ordered original nodes.

| Route through reader and order | Instructions | Ordinary cycles |
|---|---:|---:|
| Masked, even | 23 | 32 |
| Masked, odd | 24 | 33 |
| Split and insert, even | 54 | 99 |
| Split and insert, odd | 55 | 100 |
| Split and reject, including HALT | 46 | 91 |

The ordering contributes eight instructions and cycles for even x22
and nine for odd x22. Rejection happens before ordering.
`segment` covers both outcomes and all fuel cutoffs with zero HASH
blocks. The success cost bounds the rejection path.

## Continuations

The [draw handoffs](../src/VerifierOrderDraw.lean) preserve the ordered
registers, advanced pointer and all memory. `Done.owner_draw` sets
layer zero and its control row in three steps. `Done.next_draw`
requires x23 to hold a layer `l < 3` and x4 to point to
`Verifier.rows + 272*l` at reader entry. Four steps advance both and
take the back-edge. Both establish the actual draw code at PC 8188.
The additional writes are confined to x3, x4 and x23.

At either repeating site, [`Done.parent_call`](../src/VerifierOrderParent.lean)
executes 23 more instructions to the inline HASH. It halves x22,
keeps the advanced x24 and preserves memory outside the input buffer
at bytes 4096 through 4159. The theorem checks the ECALL, HASH mode,
valid arguments, output pointer 4160 and all eight input words.
`AtParent.input` gives the exact query for arbitrary register values.
[`AtParent.circuit`](../src/VerifierOrder2752.lean) identifies it with
[`PathMerge.circuit`](../src/PathMergeCode.lean)
at step zero when the original x26 holds the kind and layer at bits
8 and 12, the halved index fits 12 bits and x28 fits five bits. The
tree word comes from x27 and both children are zero-extended.

Each continuation instruction costs one cycle. These proofs end
before executing the draw or the HASH. They do not establish the
caller state at a reader PC, the merge reduction or an enclosing loop
invariant.
