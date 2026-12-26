# One complete internal HT3 batch

[HT3LoopFull2752](../src/HT3LoopFull2752.lean) proves
`Alias29.U2752.HT3.Loop.keygen` and `.signer` for a nonroot internal
node at `full` in the two 2752 images. Each proof executes the complete
batch, including all calls required to insert new pairs. The result
selects the preceding frame and either starts the root combination
in mode two or returns to seek in mode one.

| Instruction boundary | Keygen | Signing |
|---|---:|---:|
| full | `0x15f8` | `0x5cb8` |
| right_out | `0x1658` | `0x5d18` |
| matched | `0x1508` | `0x5bc8` |
| filter | `0x16c4` | `0x5d84` |
| root combine exit | `0x1640` | `0x5d00` |
| seek exit | `0x137c` | `0x5a3c` |

## Inputs

[Input](../src/HT3LoopInput2752.lean) describes only the incoming state.
The frame in x4 differs from the root in x6, x7 is nonzero and the
hash registers have their usual values. START and END delimit r records.
USED starts at OUT and STOP gives a positive capacity C. The record
allocation accommodates r + C slots before OUT. The two child pointer
arrays follow the output allocation. Their pointers name readable,
8-byte aligned 32-byte records above the hash packet. The parent frame
precedes this frame and supplies a fitting modulus. The theorem uses
the labels and values actually read by the program.

## Loop and output

[run](../src/HT3LoopRun2752.lean) also works directly from right_out
with an existing output prefix. Each comparison or row ending consumes
one turn. A label hit first executes the [old-pair lookup](TopBatchNext2752.md)
up to COMPLETE, fixed at the original END. Reuse emits that earlier
pointer. A miss invokes [matched](HT3Matched2752.md). The reply determines
the record, twin marks and next machine state. The continuation works
for every possible reply. END advances by 32 bytes per new pair.

A new twin mark can invalidate a pointer already in the output.
[updated](../src/HT3LoopRefresh2752.lean) preserves the pointer prefix
and refreshes all flags from memory after each insertion. This refresh
is a proof operation. The actual program reads the flags during
filtering. On exhaustion or filling the array, the stable filter
retains exactly the zero-flag entries and writes the final USED.

[History.order and History.current](../src/HT3LoopOrder2752.lean)
show that the pre-filter list contains every new pointer in allocation
order and reports each record's final flag. `Batch.unchanged` preserves
aligned 32-bit words outside the hash packet, END, COMPLETE, USED,
record allocation and output allocation. The register frame preserves
the hash registers and x6.

## Price and scope

For left length L and right length R the turn bound is (R + 1)L.
With B actual calls, each consuming one block, the step bound is

```
setup + (7r + 16)(R + 1)L + (7(r + C) + 58)B + 8C + 10
```

Setup takes 10 steps for an empty left list and 11 otherwise. The
simulation budget substitutes C for B. Cycles equal steps + 147B.
[History](../src/HT3LoopCost2752.lean) records the exact actions,
reply steps and filter cost. Each new pair adds 43 instructions,
the twin scan (at most 7n + 8 for n records currently in use), and
six or seven instructions to append its pointer.

The theorems construct a lockstep oracle computation for this segment.
Deriving the input layout from the outer traversal, continuing after
the exit, and identifying the computation with a separate high-level
tree specification remain outside these results.
