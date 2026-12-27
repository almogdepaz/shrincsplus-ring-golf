# Using the actual owner callback return

[SignOwnerReturned](../src/SignOwnerReturned.lean) links the
[180-field result](SignerOwnerEmitted.md) to a single execution of
the owner offer, including the intermediate machine state and charge.
The statements are in `Alias29.U2752.Signer.Scan`.

`Attached.Route.Records.issue` runs an offer without assuming how
the reply will be classified. Its result includes the one-block run,
the exact callback endpoint and the charge for reaching it. If x10
there is 1, the continuation proves typed output from that same
endpoint and from the start of the offer. The output assumptions
are needed only in that branch.

`Stores.OwnerOffer.Callback.Done.selected_iff` derives the screen
status and absence of a twin veto from x10. A resumed search has
0x2000 in x10. The other unsuccessful returns have 0 or 4.
`Done.selected_draw` states the equivalent selection condition using
the decoded carry, index and screened HT0 word.

For callers that already issued a callback, `Records.from_return`
takes that callback's `Done`, the caller's link equality and x10 = 1.
The link determines the owner height. The continuation requires no
new count table, budget test, callback entry proof or decision. It
executes from the returned state through HALT with zero additional
compressions and at most `676 * ownerHeight + 80889` cycles.
`Records.Tail.prepend` restores the original callback's measured
charge to recover the full `Records.Emitted` conclusion.

The continuation uses the actual entry pair's validity, path records,
table and selectors, list and menu links, scan padding and sibling
bounds. The fixed-field ranges need only hold for the values used by
the reply. `OwnerFinish.SourceBounds.ranges` supplies them from bounds
on the entire bank when available. Carrying these inputs from owner
search to the winning offer remains the caller's obligation.
