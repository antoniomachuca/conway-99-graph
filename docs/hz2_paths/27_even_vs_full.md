# Path 27. Even vs full quotient on three certified K-type cubes

Task D1 (`evenfull-omarchy`), 2026-10-28. Spec: prompt 23 §5 / prompt 24 §7. Question: with (S)/(So), i.e. the full quotient, are the K-type cubes much easier than with the even quotient? This decides whether route 2(b) of note 21 is worth building.

Everything here is a run of the Python quotient encoder (`scripts/z2_quotient_cnf.py` through `qcnf.py`). That encoder has no Lean bridge. A full-quotient `s UNSATISFIABLE` with drat-trim `s VERIFIED` is **PROVED at CNF scope** and nothing more. hZ2 stays **PENDING**.

## Setup

- Machine: omarchy. Run dir: `~/conway_kit/z2_evenfull_20261028` (`provenance.txt`, `build.py`, `run.sh`, `status.log`, solver logs, `.check` files, DRAT of the full runs).
- Generator: `~/conway_kit/z2_twincount_20261022/qcnf.py`, sha256 `faf27909…` (same as the 10-22 provenance). `build.py` calls `qcnf.encode(d, even)` for both modes and writes both base CNFs. They are byte-identical to the recorded `qall_even.cnf` (`ca62e390…`, 168,315 vars, 1,004,199 clauses) and `qall_full.cnf` (`cb4ce206…`, 328,125 vars, 1,849,260 clauses).
- Cube units: `kc/kc_NNNN.txt` give 21 units on the kind-2 variables P(o, mate o) in the even numbering. `build.py` maps each one to its orbit pair (a, b) using the even encoder's `P` table, then to `P[a, b]` in the full encoder. The two numberings differ: even 163 becomes full 244, even 317 becomes full 475. The `kcubes.py` docstring says "P var = 2 idx + 1 in the even and full encodings". **The claim is false according to the current state of the repository** for the full encoding. It holds for the even encoding, which is the only one the 10-22 cubes used.
- Each even cube CNF is the header, then `qall_even` and the units, the same as `run_cubes.sh`. Its sha256 equals the prefix logged in `status_cubes.log` on 2026-10-22, so the even files are the ones certified then.
- Solver: CaDiCaL 2.1.3 (`~/conway_kit/tools/cadical2/build/cadical`), default options, `nice -n 10`, 6 h cap, all six runs in parallel from 20:59:54 +01:00. DRAT only on the full runs. drat-trim (`~/conway_kit/tools/drat-trim/drat-trim`) ran with `-t 50000` on every full `s UNSATISFIABLE`. Kissat 4.0.4 (`~/conway_kit/tools/kissat/build/kissat`) was ready for crash reruns. No run crashed, so it was never used.
- Wall time is the driver's wall clock. CaDiCaL's process time is within 3 s of it. The six jobs shared the 16 cores, so a timing is only comparable to other timings in this batch.

## Results

### Cube 76 (|K| = 7, max K-degree 2)

| encoding | vars / clauses | sha256 | conflicts | wall | rc | verdict | drat-trim |
|---|---|---|---|---|---|---|---|
| even | 168,315 / 1,004,220 | `75f66a2930d5725f` | 20,511 | 18 s | 20 | `s UNSATISFIABLE` | not run (certified 10-22) |
| full | 328,125 / 1,849,281 | `8ba3feb717f2aebd` | 14,928 | 25 s | 20 | `s UNSATISFIABLE` | `s VERIFIED` (core 23,257 clauses) |

### Cube 282 (|K| = 5, max K-degree 2)

| encoding | vars / clauses | sha256 | conflicts | wall | rc | verdict | drat-trim |
|---|---|---|---|---|---|---|---|
| even | 168,315 / 1,004,220 | `c52e37363ee902fc` | 798,042 | 325 s | 20 | `s UNSATISFIABLE` | not run (certified 10-22, Kissat) |
| full | 328,125 / 1,849,281 | `61e505fa5e2bc161` | 27,800 | 29 s | 20 | `s UNSATISFIABLE` | `s VERIFIED` (core 12,555 clauses) |

### Cube 918 (|K| = 5, max K-degree 2)

| encoding | vars / clauses | sha256 | conflicts | wall | rc | verdict | drat-trim |
|---|---|---|---|---|---|---|---|
| even | 168,315 / 1,004,220 | `1e26fce384f62345` | 1,517,385 | 588 s | 20 | `s UNSATISFIABLE` | not run (certified 10-22) |
| full | 328,125 / 1,849,281 | `9afe1256b93cc102` | 1,629,296 | 1052 s | 20 | `s UNSATISFIABLE` | `s VERIFIED` (core 193,689 clauses, 482 s) |

### Ratios (even conflicts / full conflicts, same batch)

| cube | even | full | ratio |
|---|---|---|---|
| 76 | 20,511 | 14,928 | 1.37 |
| 282 | 798,042 | 27,800 | 28.7 |
| 918 | 1,517,385 | 1,629,296 | 0.93 |

## Remarks

- **Baseline reproduction.** The even reruns of 76 and 918 match the 10-22 conflict counts exactly (20,511 and 1,517,385), so DRAT output does not change CaDiCaL's search here. Cube 282 does not match: 798,042 now against 981,414 on 10-22, on a byte-identical CNF (sha256 `c52e3736…` both times). On 10-22 that CaDiCaL run's DRAT was `s NOT VERIFIED`, and the cube was later certified by a Kissat rerun. I checked the possible causes against the logs:
  - *File:* the same. The sha256 is identical.
  - *Binary:* the same. Both logs print `Version 2.1.3 f13d74439a5b5c963ac5b02d05ce93a8098018b8`, and `tools/cadical2/build/cadical` has not changed since 2026-10-14.
  - *Options:* the same. Both runs use defaults. The option and section lines differ only by the `proof tracing` and `closing proof` sections that DRAT adds.
  - *DRAT on or off:* this is not the cause. 76 and 918 had the same DRAT change and reproduce exactly. For 918 the whole periodic report trace is identical once the time and memory columns are removed.
  - *Where 282 splits:* the first 401 report lines of the two runs agree. They first differ at line 402, deep in the run, where one counter reads 617,056 on 10-22 and 617,055 today. The traces separate from there.

  CaDiCaL is deterministic for one input, binary and option set. A one-unit split deep into the run, in the same run whose DRAT drat-trim rejected, fits the single-bit RAM fault recorded for omarchy (memtester, 2026-10-22). This is an inference and has not been proved. The 10-22 count 981,414 is not a valid baseline for 282, so the table uses today's count. The certified even verdict for 282 comes from the 10-22 Kissat 4.0.4 rerun (`rerun/kc_0282.kis.log`: 2,082,440 conflicts, drat-trim `s VERIFIED`). That count is from another solver and does not enter the ratios. Today's even run of 282 has no DRAT either, so its count could carry the same kind of error. Only the full-quotient verdicts are certified in this batch.
- **Status.** The three full-quotient cube refutations with `s VERIFIED` are PROVED at CNF scope (Python encoder, no Lean bridge). The three even reruns carry no DRAT. Their verdicts were certified on 10-22, so the reruns add only conflict counts (EXPLORED as measurements).
- Three cubes are a small sample, and one run per instance gives no variance estimate. CaDiCaL's conflict counts can move by large factors under small changes to the formula, and the full CNF is a different formula, not just a stronger one.

- drat-trim cores for the full runs: 23,257 clauses (76), 12,555 (282), 193,689 (918), each out of 1,849,281, with 0 RAT lemmas. I did not check which constraint families, (S)/(So) or even ones, make up the cores.

## Verdict

**Mixed.** The full quotient needs ≥ 5× fewer conflicts than the even quotient on one cube of three: 282 (28.7×). On 76 the gain is 1.37×, which does not count as a gain at this sample size. On 918 the full run took 7% more conflicts and about 1.8× the wall time on a CNF nearly twice as large. So the criterion "full is ≥ 5× fewer conflicts on all three cubes" fails. This batch does not show that (S)/(So) make the K-type cubes uniformly easier for CaDiCaL, and so it does not justify route 2(b) of note 21 on solver-cost grounds. The three full-quotient refutations are PROVED at CNF scope only (Python encoder, no Lean bridge). The conflict comparisons are EXPLORED measurements from one run per instance. hZ2 stays PENDING. Following the decision gate, no runs on cubes 0, 897, 1002 or 1009 were started.
