# Carrying the path fields to owner search

`Attached.Route.to_seek_prior` in
[SignPathRoute](../src/SignPathRoute.lean) starts from the paid
candidate at 0x13c0. On reaching owner search it gives the existing
`Search` postcondition and a `Records` value. These records carry

* the HT3 path and three lower paths with their input states, output
  states, pairs and modulus tables,
* the saved profile and path cursor selected by the decoded coordinates,
* the owner height and index read back from 4376 and 4368, and
* equality of every path padding word with the live scan state.

The allowance is the three tree budgets plus the ordinary ring
price at the decoded height. A miss retains the corresponding retry
postcondition. A stop uses the same rejection proof as the original
route. The original request and storage theorems remain available.

## Which code preserves the path

The path area is the interval [0x70d80, 0x710e0). In
[SignPathStages](../src/SignPathStages.lean), `Span` preserves every
word there. In [SignPathGaps](../src/SignPathGaps.lean),
`Inputs.handoff_framed` exposes the intermediate reveal state and
proves that the mark copies and next call preserve the area. The
dispatcher and lower walk retain the padding words while writing
the selected sibling pairs.

`RingRows.to_menu_path` retains the area through the 44 ring rows
and final copies. `Stores.Menu.to_seek_path` retains it through the
menu clear and owner tree setup. These use the stronger
`RingRows.PathStorage`, which includes the original storage intervals
and the path area. The existing support predicate for the caller's
projection is unchanged.

`PathCalls` asks for the original tree report plus a path frame from
tree entry to result PC on a selected return. The terminal and miss
cases need no extra frame. The surrounding execution proves all
other preservation up to owner search. `Records.move_saved` uses
the intervals of the first owner return. `Records.move_fixed` uses
the memory intervals retained by an owner menu result.

Given the selected owner path output, `Prior.complete` and
`Prior.frames` supply the walk and frames required by
[the path field proof](SignerPathWire.md). Actual tree-body reports,
owner selection, sibling bounds and zero padding at scan entry are
separate requirements.
