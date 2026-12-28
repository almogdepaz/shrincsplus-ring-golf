# Testing the proposed failure log at 2,752

Run `python3 -I -B docs/reduction/scripts/fs_owner_replay.py` from
the repository root. The [test](scripts/fs_owner_replay.py) assembles
the [candidate](FSOwnerImage2752.md) in memory, checks its instruction
digest and leaves the installed images unchanged. Allow several minutes
and about 233 MB of temporary storage. Use `--scan-only` for the short
control-flow test.

The scan test resumes at each of the six callback exits with status
4. It checks the log contents, paid count, salt progression and return
path. A mixed history exercises repeated addresses and nearby eligible
addresses. Two further histories use all 26 paid slots with distinct
owner or HT0 failures. For each exit the last salt is tested both
as a paid failure and as an excluded address. Injecting the callback
result leaves the internal offer loop untested on these failure paths.

The full test runs the key generator and proposed signer in the RV64
simulator on the synthetic table of Uniform2754WorkerThreeSignerVisit.
It uses two messages sharing the upper tree. Each signing run makes
3,256,079 calls, of which 3,256,075 are common. The integer reference
verifier accepts both signatures in 2,257 calls each. The test matches
the initial request against the signing ticket, the last three against
key generation and the intervening requests, with multiplicity, against
the common signing trace.

These are finite checks on synthetic replies. They leave the RV64
verifier, the general image proof and the probabilistic work bound
outside their scope.
