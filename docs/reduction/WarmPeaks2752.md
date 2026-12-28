# Menu resource measurements at 2,752

The [per-piece CSV](WarmPeaks2752.csv) covers the
[packed schedule](WarmPieces2752.md) from q=12 through q=28.
Each row represents one process. For a given q the table below
identifies the largest resident set and adds user and system CPU
seconds over **all** pieces of that load.

| q | Pieces | Highest RSS piece | RSS in bytes | CPU seconds |
|---:|---:|---|---:|---:|
| 28 | 75 | 28-28-s8f-b0-g2 | 5519851520 | 246.69 |
| 27 | 75 | 27-27-s2o-b0-g0 | 4324114432 | 229.02 |
| 26 | 75 | 26-26-s8f-b0-g2 | 3893297152 | 225.20 |
| 25 | 75 | 25-25-s9o-b0-g2 | 3885039616 | 223.91 |
| 24 | 47 | 24-24-s11f-b1-g2 | 4404592640 | 158.54 |
| 23 | 47 | 23-23-s11f-b1-g2 | 3357720576 | 145.92 |
| 22 | 47 | 22-22-s11f-b1-g0 | 3154329600 | 134.52 |
| 21 | 39 | 21-21-s11f-b0-g3 | 3122872320 | 120.66 |
| 20 | 39 | 20-20-s11f-b0-g2 | 2827108352 | 122.99 |
| 19 | 39 | 19-19-s11f-b0-g3 | 2348154880 | 117.99 |
| 18 | 31 | 18-18-s11f-b0-g3 | 2139799552 | 103.16 |
| 17 | 31 | 17-17-s11f-b0-g3 | 1711063040 | 99.76 |
| 16 | 31 | 16-16-s11f-b0-g2 | 1593278464 | 99.50 |
| 15 | 31 | 15-15-s2o-b0-g0 | 1377681408 | 94.62 |
| 14 | 31 | 14-14-s2o-b0-g0 | 1249345536 | 85.88 |
| 13 | 27 | 13-13-s2o-b0-g0 | 1132478464 | 72.81 |
| 12 | 27 | 12-12-s2o-b0-g0 | 1033863168 | 65.14 |

The maximum RSS was **5,519,851,520 bytes**. The total was
**2,346.3185 CPU seconds** (0.652 thread-hours), leaving 4,853.6815
seconds out of 7,200 for the rest of the warm calculation.

## Scope

The sweep ran sequentially with one Lean thread. It used a shared
development import of the concatenated Init modules, including the
paired row calculation. The generated probes use the public imports
separately. The process resource usage includes Lean startup and
import, both kernel checks and Lean shutdown. It excludes the
measurement driver, initial compilation of the shared import and
any later assembly. The RSS monitor stopped a trial if it sampled
more than 6.9 billion bytes. All entries in the CSV completed
successfully. Each CPU column is rounded to 0.0001 s before summing.

The schedule has 203 front and 141 rear batches. Counting four
orientations per rear batch gives 767 pieces. A rear state thus
appears in four CSV rows. The generator's `--list q` gives the state
counts and the requested roots. Each measured name, count and list of
roots was checked against it, with a separate check for duplicate or
missing names. See [the probe description](WarmPieces2752.md) for
the two reference checksums and the weaker tests on the other pieces.

The cost assumes that each independent piece is evaluated once.
Combining passes in a single kernel reduction can increase the peak,
and repeating a pass for another consumer adds its cost again.
The downstream joins, lane calculations, duals and final comparisons
still require their own time and memory checks.
