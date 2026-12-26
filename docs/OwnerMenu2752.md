# One owner tip including its menu call

[OwnerMenuCall2752](../src/OwnerMenuCall2752.lean) and
[OwnerMenu2752](../src/OwnerMenu2752.lean) compose the
[owner tip](OwnerTip2752.md) and the [menu](SignMenuRun2752.md) for
heights 4, 5 and 6. The menu call, any cold-cache chain calls and the
root HASH all use one fixed answer function.

## Entry

`OwnerMenu.Entry` takes the matching PC, the frame and list conditions of
`OwnerTip.Ready`, and the following caller facts.

* The frame begins at or above 0x101000. The list begins at or above
  0x104000 and the next 32-byte record ends at or below 0x800000.
* The owner number at frame offset 40 is below 64. Fewer than 616
  older entries are present.
* The signer ports have x2 = 0x18d0, x5 = 0, x10 = 0x2000, x11 = 64
  and x12 = 0x2040.
* `Menu.Table` holds and the two degree bytes at 5120 are at most seven.
  The table predicate follows from `Menu.initial` and `Menu.Table.keep`
  given preservation from the signer loader.

The proof derives the menu arguments by executing the seven entry
instructions. In particular, the byte offset equals 32 times the number
of older records. The fixed bounds cover all three heights. Establishing
the narrower per-height capacity at a particular visit remains with the
tree walk.

## Execution and result

`OwnerMenu.run` supplies the paid path to the actual root setup at
0x6f60 and the paid path from there to seek or resume. The root query
uses the child values at that intermediate state and the pointer
selection at entry. `OwnerMenu.priced` charges the two half flags from
the entry state, with one block for the root and 24 allowed blocks per
cold half. `OwnerMenu.piece` uses the common 49-block upper bound. These
are compression allowances. The ordinary cycle counts for the wrapper
are separate in `OwnerTip.prepare` and `OwnerTip.finish`.

`OwnerMenu.Result` gives both root words, both opening links, the label,
the first matching twin if one exists, updated END, unchanged START
and the exact return branch. Its scan uses the older values from the
entry state. The output also retains the signer ports, the saved walk
registers and the position restored at 0x2008. The frame excludes menu
scratch, the owner's cache, the new record, the updated frame word and
the matching twin word. `Result.keeps`, `Result.table` and `Result.degree`
support another visit.

The parent reduction consumes x27. The new `Cached.WalkRegs` tracks
x26 and x27 together through cached sides, filled sides and the root
calculation. `Menu.call_walk` proves the x27 equality in addition to
the original `Menu.call` result. The existing public cached and menu
theorems remain available as projections. `Result.divisor` preserves
x27 through the subsequent scan and stores.
