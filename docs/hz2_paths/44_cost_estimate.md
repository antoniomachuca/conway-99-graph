# Path 44. Cost of the sparse K-types, from random probes

Date: 2026-10-31. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).
Run directory, left intact: `~/conway_kit/z2_cost_20261031/` on omarchy.
Logs kept: `status.log`, `probes.jsonl`, `nodes.jsonl`, `stop_r03.log`. No solver is still running.

## Short answer

The sample does not give a usable CPU-hour total for r00–r07. Five types were measured at T = 600 s, 16 probes each: r02, r01, r04, r07, r03. r05, r06 and r00 were not measured.

On r01, r04 and r03 more than half the probes stopped at depth 5 without a leaf. The average over the probes that did return UNSAT is then conditional on those probes. It is not an estimate of the type, and it is not a lower bound.

On r02 and r07 the censoring rule does not dominate, and the leaf mean is still not a number to put on an HPC form. It is Knuth's average, and in this sample a few probes with a large branching-factor product pull it orders of magnitude above the median. The bootstrap 90% interval on that mean is hundreds of thousands of hours wide.

No type was refuted. hZ2 stays PENDING. None of r00–r07 is removed.

## Method

Knuth's random probe on the partner-orbit split. Levels 1 and 2 are the Lean normal form. Deeper cubes are Python splits in the `freeReps` order, labelled estimation only, not Lean-bridged. A probe that reaches depth 5 below level 2 with no leaf is censored. T = 600 s. CaDiCaL 2.1.3, `-t 600`, no DRAT, `nice -n 10`, at most 8 processes. The leaf estimator is the product of the branching factors along the path, times the leaf time.

The driver reruns a type at T = 1800 s only for r02, and only if more than half of those 16 probes are censored. r02 had 7 censored, so that rerun did not run. r01, r04 and r03 were majority-censored and were not rerun either.

Smoke, before the probes: the easy all-negative cube used by the driver, UNSAT, rc 20, 0.39 s, RSS 342 MB. EXPLORED.

One CaDiCaL process on `r02-primary-003` at level 2 exited rc 139. That run counts for nothing. The driver retried it, and the recorded r02 probe is the retry.

## Probes

Leaf hours are `estimate_leaf_s / 3600` on UNSAT leaves only. The mean and the 90% bootstrap interval are the driver's, 10,000 resamples, seed 20261031.

| type | probes | censored | UNSAT leaves | leaf median (h) | leaf mean (h) | 90% interval (h) |
|---|---:|---:|---:|---:|---:|---|
| r02 | 16 | 7 | 9 | 137 | 4.99×10^5 | 2.4×10^4 to 1.13×10^6 |
| r01 | 16 | 13 | 3 | 8.56×10^5 | 6.06×10^5 | 2.85×10^5 to 9.27×10^5 |
| r04 | 16 | 11 | 5 | 2.78×10^4 | 3.04×10^5 | 1.2×10^4 to 8.44×10^5 |
| r07 | 16 | 0 | 16 | 391 | 9.36×10^5 | 2.62×10^5 to 1.68×10^6 |
| r03 | 16 | 14 | 2 | dropped | dropped | dropped |
| r05 | not measured |  |  |  |  |  |
| r06 | not measured |  |  |  |  |  |
| r00 | not measured |  |  |  |  |  |

r03's two leaves are 877 h and 1.22×10^8 h. With 14 of 16 probes censored, those two numbers are not a mean for the type.

r02's nine leaves, in hours: 0.19, 93, 101, 137, 137, 1.05×10^5, 1.08×10^5, 9.87×10^5, 3.29×10^6. The median sits on the two 137 h probes. The mean is the last three. r07 is the same shape with no censoring: nine of the sixteen leaves are under 600 h, and four are above 2×10^6 h.

No probe returned SAT. Peak RSS on a logged node was 495 MB.

## What this says for a machine request

A job is one CaDiCaL 2.1.3 process on a streamed CNF (`p cnf 963144 …`, base plus the v2 cut tail plus units). Plan on about 1 GB of RAM per job. Eight jobs fit the cap used here. Proof disk was not measured: DRAT was not turned on, and the run directory is a few hundred kilobytes of logs.

There is no total core-hour figure in this note. For r01, r04 and r03 the censored majority means the leaf average is not the cost of the type. For r02 and r07 the leaf mean is a real sample average, and the 90% interval is most of that mean, so it is not a budget. Raising T from 600 s to 1800 s was the prescribed next step for a majority-censored type. It was not done.

## Stop

r03's 16 probes were allowed to finish. The driver had already opened r05. Those r05 walks were stopped with `SIGTERM` on the driver and `pkill -TERM -f '[c]adical2/build/cadical'` (and the same bracket pattern for Kissat, which was not running). Eight r05 records in `probes.jsonl` are `crashed: true` from that stop. They are not a sample. r06 and r00 were not started. Nothing in `~/conway_kit/z2_cost_20261031/` was deleted.

## Status

| item | state |
|---|---|
| smoke cube | **EXPLORED**. UNSAT in 0.39 s. Not a type |
| r02, r01, r04, r07, r03 probes | **EXPLORED**. No DRAT, not Lean-bridged below level 2 |
| rc 139 on `r02-primary-003` | counts for nothing. The logged probe is the retry |
| r05, r06, r00 | not measured |
| Kissat on 20 leaves, DRAT on 3 leaves | not run |
| hZ2, r00–r07 | **PENDING**. None removed |

## What was not done

r05, r06 and r00. The T = 1800 s rerun on the majority-censored types. Kissat against CaDiCaL on the first 20 leaves. DRAT overhead on 3 leaves. Any total that could be pasted into an HPC request as the cost of the eight types.
