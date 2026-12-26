# Installed words for the two children of the HT3 root

[HT3BeforeStatic2752](../src/HT3BeforeStatic2752.lean) reads the root,
its children and their children from the actual frame installer. In
the namespace `Alias29.U2752.HT3.Before`, `install` runs the nine
ordinary instructions after leaf return and the 823-frame setup
within a further 60,915 cycles. The saved return address is read at
`0xb2000`. The resulting `Initial` includes the root register, HASH
ports, link and 19 concrete heap words. `Preserved` specifies which
equalities suffice to reuse these facts after intervening execution.

[HT3BeforeLists2752](../src/HT3BeforeLists2752.lean) gives both layouts
and proves the address, capacity and space requirements for the two
internal batches. At entry to the full handler on frame 3 the dynamic
input `Incoming` provides the current frame and mode, the two old
record counts and the four grandchild list cursors and readable slots.
There can be up to 7,183 old records per child and up to 1,492 pointers
per grandchild. The two output arrays start empty.

[HT3BeforeTransfer2752](../src/HT3BeforeTransfer2752.lean) shows that
each completed [frame-3 batch](HT3Loop2752.md) preserves the pending
lists for frame 2 and returns to seek in batch mode on frame 2. The
length and aligned pointers of the right list come from the actual
filter result. This transfer preserves the register and memory facts
needed for the [last internal batch](HT3Final2752.md). The
[next seek and both batches](HT3Before2752.md) are proved separately.
Reaching the frame-3 handler with these invariants from the installed
state remains to be proved.
