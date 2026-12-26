# Lower signer leaf groups

`LowerLeaf.group_run_all` executes one complete group in HT0, HT1 or
HT2 of the 2752 signer. The entry assumptions are the loop registers,
the tree word in the packet, a valid group index and x2 = 0x18d0.
The PRF reads the two seed words from the entry state. A single fixed
answer function is used throughout.

## Execution and values

`LowerLeaf.Exact` records every ordinary instruction sequence and
every one-block HASH, with the instruction, cycle and block counts.
`Exact.runs` gives the corresponding interpreter equality for any
suffix fuel. The earlier PRF results retain their signatures.

The trace goes through these boundaries.

- `run_group_exact` and `convert` establish the PRF responses and all
  base-`P_F` coefficient values.
- `AtChain.run` sets up each Horner evaluation and the packet. The
  selected index comes from the caller's stack. The subtraction in x6
  determines whether the signer writes the current mark.
- `mark` proves the three stored words and pointer increment on a hit
  and the unchanged memory and pointer on a miss. It includes the
  endpoint test after each mark, including the final one.
- `turn_run` combines the mark, dispatch, required paired loads and
  HASH. `hash_run` uses the live eight-word packet. It checks the
  updated field representation and preserves the tree index at 0x2008.
- `all_chains` covers the 21 or 22 chains, including all nine
  absorbing chains. `Body.path` records the mark sequence and final
  endpoint store. The dispatch then copies the final three nodes.
- `Group.trace` supplies the execution prefix through conversion and
  the sequence of leaf runs. `GroupFrame` preserves x1, x2 and memory
  outside the scratch, this group's outputs and this layer's mark
  buffer. `GroupFrame.buffer` also preserves the buffer when the
  selected index lies outside the group.

## Costs

`loop_price` sums the instruction and cycle counts of the chain
loop, including the measured selector and paired-load counts from
`LowerFold.totals`. Each HT0 or HT2 leaf makes 1,113 chain hashes.
Each HT1 leaf makes 924. A selected leaf spends four more instructions
and cycles per mark, for 4,536 extra cycles in HT0 and HT2 or 3,784 in
HT1. `ResultLeaf.charged` and `leaves` bound this extra charge once
per group, using the increasing leaf number and unchanged selected
index. `group_prices` checks the following figures.

| Layer | Leaves | Exact HASH blocks | Cycle ceiling |
| --- | ---: | ---: | ---: |
| HT0 | 12 | 13,369 | 2,929,144 |
| HT0 | 8 | 8,913 | 1,830,671 |
| HT1 | 12 | 11,101 | 2,555,253 |
| HT1 | 8 | 7,401 | 1,576,872 |
| HT2 | 12 | 13,369 | 2,929,145 |
| HT2 | 8 | 8,913 | 1,830,672 |

The cycle ceilings allow 25 instructions for the output copy and
branch of each leaf. They include the group's PRF, conversion and
all chain work. The seven instructions at subroutine entry are separate.
The group theorem stops at the next group head or the caller's return
PC. Composition across groups and the subsequent tree search are
separate steps.
