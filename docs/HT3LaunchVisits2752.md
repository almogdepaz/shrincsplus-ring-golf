# Retained marks from the loaded signer

[HT3LaunchVisits2752](../src/HT3LaunchVisits2752.lean) connects the
[paid signer prefix](HT3LaunchSigner2752.md) with the
[mark witnesses at the first parent](HT3LaunchRetained2752.md).
The namespace is `Alias29.U2752.HT3.Launch`.

`invocation_retained` starts at the tree call. Its result includes
`First sk h t`, an interpreter run to that same `t`, and
`Retained.Range h s t 0 389340 i` for its actual instruction count
`i`. Applying `Retained.all_marks` supplies the state at any valid mark
store and execution witnesses before and after that state.

`loaded_signer_retained` includes the four instructions from the loader
to the tree call. For every key, message and fixed HASH, the run reaches
`0x5a3c` using 380,724 blocks, at most 31,226,469 instructions and at
most 89,047,881 cycles. The four instructions are part of each visit's
prefix.

`tree_retained` passes the original invocation, run, bounds, first parent
and retained range to the continuation. Its paid prefix binds at the
exact state reached by the interpreter. The continuation supplies the
remaining path with allowance `b`, giving a total allowance of
`380724 + b` blocks from the tree call.
