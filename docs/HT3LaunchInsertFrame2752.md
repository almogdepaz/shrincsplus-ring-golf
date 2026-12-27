# HT3 frames after the first parent insertion

[HT3LaunchInsertFrame2752](../src/HT3LaunchInsertFrame2752.lean) proves
`HT3.Launch.Loaded.first_insert_frame` for both keygen and signing.
It gives the original `FirstInsertion` witness and the fields needed
to resume, all for the same final state. The existing execution bound
is unchanged. From the first parent seek, the segment uses two HASH
blocks, at most 170 instructions and at most 464 cycles.

`InsertFrame.keep` covers the interval from `0x94000` to `0x96080`
with the upper endpoint excluded. It includes frames 128 and 257.
Two doublewords in frame 256 can change.

- The word at offset 24 holds the updated cursor and STEP.
- The first word contains START and the updated END. `Inserted.startEq`
  preserves its low half, so START remains `0x48f450`.

The prior draw proof tracked a narrower interval for table readiness.
Here the right draw and first successful comparison carry the wider
interval through the actual memory writes. This preserves the parent
field at offset 20, which points to frame 128. At the return to the
resume code, x4 names frame 256, x7 is zero, and the persistent HASH
and control registers still match their values at the parent seek.
The next resume instructions are outside this segment.

`Loaded.first_insert_keep` also preserves x2, the word at `0x2008`,
and the interval `[0x80000, 0xb2010)` apart from those two doublewords
and the first doubleword in frame 513. This includes the full triple
buffer and saved caller link. The [next tip proof](HT3LaunchFourth2752.md)
uses this larger interval to recover frame 514 after the ascent.
