# Attached tree calls and the owner menu

[SignMenuRoute2752](../src/SignMenuRoute2752.lean) defines the boundary
between a lower tree and the path that follows it. The namespace is
`Alias29.U2752.Signer.Scan.Attached.Route`. A `Request` starts at the
first instruction of the tree and includes its link, shifted `treeIndex`,
cursor, and state base. A `Report` ends at the result PC after the
tree has restored its link.

The tree supplies the return status, state base and memory frame.
A selected pair also supplies x17 and x18, its trail, the reveal digits
and preservation of the cursor. The path code is responsible for
advancing that cursor. The digit bounds used by the menu refer to
the decoder bytes at 5120 and 5121, separate from the reveal digits.

The memory predicate `Keep A` includes the retry words, history,
saved counters and pointers, decoded fields and the caller's chosen
additional words `A`. The state after decode serves as the reference
for the decoded fields. The original scan serves as the reference for
the additional words and retry data.
