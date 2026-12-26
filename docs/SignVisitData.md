# Carrying the signing tree through the scan

[SignVisitData](../src/SignVisitData.lean) joins the saved path, count tables
and loaded menu data in one memory predicate for the 2,752-byte signer.
Each witness names a single tree chosen at the actual entry with the
specified mark. Its 822 records, labels, relocated children and path
tables are available together at a live scan. The tree need not be chosen
before the startup run.

* `VisitData.setup` starts at the successful tree return with the PC set
  to `0x1018` and reaches the initial live scan with 26 paid slots. It uses
  at most 55,507 instructions and 55,654 cycles, including one compression.
* `VisitData.failed` handles the failure update given the failure site,
  counters and frame back to the live scan. It carries the same projection
  to the next attempt. The loaded data lies in the existing retry frame.
* `VisitData.cost` lifts a bound on the executable tree and a proof of the
  paid visits for this invariant to the compression bound for the official
  signer. The invocation bound, setup allowance and paid visits are
  hypotheses of this result.
