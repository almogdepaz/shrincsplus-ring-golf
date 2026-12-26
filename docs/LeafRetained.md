# HT3 signer mark retention and reveal

The theorems in `Alias29.U2752.Retained` connect the actual signer
leaf loop to the 22 records copied by the HT3 reveal. For leaf
`f < 412`, digit `d < 22` and step `k ≤ last d`, the retained slot is

    i = 945*f + (43*d - 1) + k

The subtraction saturates at zero. Digit zero ends at step 41 and
all other digits end at 42. There are 389,340 slots, including each
endpoint. The three fields read by the reveal are as follows.

| Address | Stored field | Read by the reveal |
|---|---|---|
| `0x830000 + 16*i` | x13 | 64-bit load |
| `0x830008 + 16*i` | x14 | 64-bit load |
| `0xe40000 + 4*i` | low 32 bits of x15 | 32-bit load, zero-extended |

## Proof of retention

[LeafRetained](../src/LeafRetained.lean) defines `Range`. Every mark
in a completed interval has a `Visit` to the actual state immediately
before its store. A visit records an interpreter trace from entry to
that state, the ready registers and a trace from there to the final
state. The two lengths add up to the full instruction count. Output
fields equal the live registers with the store and load widths above.
The interval preserves all earlier slots, including the other word
of an aligned doubleword touched by a 32-bit store.

[LeafRetainedRound](../src/LeafRetainedRound.lean) proves the step
through either the plain or absorbing HASH path.
[LeafRetainedChain](../src/LeafRetainedChain.lean) includes the final
mark and endpoint write and covers all 945 positions per leaf.
[LeafRetainedGroup](../src/LeafRetainedGroup.lean) checks the PRF,
coefficient array, export stores and dispatch against the retained
ranges. Equal instruction counts and a common start state under a
fixed answer function identify the destination state uniquely.

[LeafRetainedTree](../src/LeafRetainedTree.lean) proves `signer`.
Given PC `0x5808`, x11 zero and the input key buffer, the theorem
reaches `0x583c` in 31,165,296 instructions, 88,986,561 cycles and
380,723 HASH blocks. In addition to the [complete leaf run](LeafTreeRun.md),
it provides `Range h s t 0 389340 31165296`. Thus `all_marks` recovers
any valid slot with its exact execution witness. No initial mark
contents are assumed.

## What the reveal reads

[LeafRetainedReveal](../src/LeafRetainedReveal.lean) proves `selected`,
`copied` and `run`. The leaf is the word at `0x1100` in the reveal
entry state. For digit `i` the step is `last i - digit[i]`.
`selected` equates the reveal's input value with the corresponding
live record from a visit. `copied` transports this equality through
any postcondition using the original reveal entry values. `run`
executes the actual code from `0x1d68` to `0x1e00` in 563 instructions
and 566 cycles. Each 24-byte record starts at `0x70a80 + 24*i`.

The caller supplies the intervening preservation fact
`SelectionsKept` for just the 22 selected records. `Kept.selections`
derives it from preservation of all slots. `Kept.below` applies to
a reveal frame whose writes end at or below `0x830000`. The caller
also supplies x2 equal to `0x18d0`, the reveal PC, a selected leaf
below 412 and the digit bounds. Reaching this PC from the packet
handoff and matching the live register values to a mathematical
chain specification remain separate tasks.
