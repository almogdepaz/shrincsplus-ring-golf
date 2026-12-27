# Absorbing verifier chains for 2,752-byte signatures

[`VerifierAbsorb2752`](../src/VerifierAbsorb2752.lean) executes the nine
digits after [the first pair writer](VerifierPairs2752.md). The theorems
are in `Alias29.U2752.Verifier.Absorb`. They apply to all four layers,
both lengths of the plain prefix and any hash function.

## One digit

For suffix position `i`, let `k` be the number of plain chains, `d` the
decoded digit at `k+i`, and `w` the row width. The three copies of the
loop body use [the same 76 instructions](../src/VerifierAbsorbCode.lean).

* [`mark`](../src/VerifierAbsorbMark.lean) loads the three signature
  limbs and the digit. The address uses the layer, tree, leaf and
  absolute digit number `k+i`. The first step is `w-1-d`.
* [`prepare`](../src/VerifierAbsorbSetup.lean) loads the pointer at
  control row offset `192+8*i` via x9. It increments x9 and sets x16
  to the row base in x8 plus `2*d`.
* [`round`](../src/VerifierAbsorbRound.lean) tests the cursor and
  reads the halfword at x16 minus two. With `n+1` calls left, this
  selects `schedule i n` from the current layer. [`schedule`](../src/VerifierAbsorbMemory.lean)
  proves that slot lies in the completed prefix. The proof uses the
  actual slot, including a zero right node in the padded pair.
  The HASH packet contains the live node and the selected pair in
  left-to-right order. The next node is `FoldRound.result` of the
  answer. The header advances by one step and x16 drops by two.
* [`loop`](../src/VerifierAbsorbLoop.lean) iterates this transition
  through the final branch. The zero-length case skips the lookup and
  keeps the original signature mark.
* [`store`](../src/VerifierAbsorbSave.lean) writes the endpoint's low
  and middle words, inserts its top bit into x24, increments x25 and
  branches. [`advance`](../src/VerifierAbsorbAdvance.lean) proves that
  the bank grows by one while all previously completed pairs remain
  available.

[`turn`](../src/VerifierAbsorbTurn.lean) combines these operations.
The initial 42 instructions, final selector test and 12 instructions
for moving, saving and branching cost 55 cycles. Every nonempty round
takes 21 instructions and 153 cycles, including one compression.

## Three groups

[`runPrefix` and `run`](../src/VerifierAbsorbTier.lean) cover any
prefix of a tier and a complete tier. [`extend`](../src/VerifierAbsorbNext.lean)
runs the pair writer and increments the next tier's limit.

| Suffix positions | Body entry | Loop exit | New pairs after exit | Cycles to next body |
| --- | ---: | ---: | ---: | ---: |
| 0–3 | 9656 | 9960 | 2 | 33 |
| 4–5 | 10092 | 10396 | 1 | 18 |
| 6–8 | 10468 | 10772 | 0 | — |

For suffix sum `n`, [`groups`](../src/VerifierAbsorbGroups.lean)
takes `546 + 21*n` instructions, `546 + 153*n` cycles and `n`
compressions. The 546 includes the two transitions and nine fixed digit
costs. `allEnds` folds the endpoint updates in execution order. The only
possible writes from PC 9656 are in the HASH workspace, the nine new
endpoint slots and the pair area. Within a tier, the [memory proof](../src/VerifierAbsorbFrame.lean)
also preserves the six fixed words of every pair.

## Entry and handoff

[`enter`](../src/VerifierAbsorbFields.lean) uses the decoded layer and
the completed plain and pair outputs. The extra assumptions are the
loaded halfword selector table at draw entry and a bound of `131 * 2^121`
on each unpacked suffix value. The corresponding one-based signature
fields are 60–68, 82–90, 103–111 and 125–133. Field 133 uses radix 262
and 120 low bits, giving the same numeric bound.

`fromDraw` starts at PC 8188 with those two assumptions and the
[successful draw and plain-chain conditions](VerifierPlain2752.md).
It adds the exact suffix costs to the previous stages. The total
compression count is `1 + newV l.val` for the initial draw and all
chain digits. `AtLeaf` gives the saved path pointer, sibling words,
rank and selector tables, control rows, untouched signature records and
the complete bank of 21 or 22 endpoints. At PC 10772, x20 points at
the last three nodes, x25 is the final count and x24 has no bits above
the endpoint mask. Leaf hashing and the subsequent tree path start
after this result.
