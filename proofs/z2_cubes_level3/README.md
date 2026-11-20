# hZ2 level-3 cube runs on the Mac (2026-10-20)

Status of hZ2: **PENDING**. Nothing in this folder refutes a full level-3 subcase.

The scripts are `scripts/solve_z2_level3_*.py` and `scripts/retry_z2_level3_batch432.py`. They
were run from the main checkout, with the exporter taken from `.worktrees/hz2-cubes`, so their
paths assume that layout. Solver: CaDiCaL, then drat-trim, with 4 worker threads.

The `.drat` files are not in git (`*.drat` in `.gitignore`). They stay in the main checkout under
the same paths. Each manifest records their sha256. The cube CNFs were rebuilt in temporary
files and were not kept. The scripts did not check the base CNF's sha256 against the Lean export.

| Run | Files | Result | State |
|---|---|---|---|
| `batch432` | `batch432.log`, `batch432/` | 432 semi-negative cubes, 60 s cap, 9 retried. The script deleted every CNF and DRAT and kept only a JSON boolean per cube. | EXPLORED. Cite the omarchy rerun of 2026-10-21 in `docs/hZ2_plan.md` for these 432, not this batch. |
| `probe24` | `probe24.log`, `probe24/` | Cubes 0 and 1 of the 12 subcases, 60 s cap: 0/24 refuted. | EXPLORED |
| `probe24_t130` | `probe24_t130.log`, `probe24_t130/` | Same cubes, 130 s cap, stopped after 16/24. | EXPLORED |
| `probe_l4_allneg24` | `probe_l4_allneg24.log`, `probe_l4_allneg24/` | y4 all-negative child of cubes 0 and 1: 23/24 `s UNSATISFIABLE` and `s VERIFIED` (lines in `verdicts/`). | PROVED at CNF scope for those 23 child CNFs only. DRAT local, not archived. |
| `probe_l4_retry_c1_s4` | `probe_l4_retry_c1_s4_t120.log`, `probe_l4_retry_c1_s4/` | The 24th child (Z2_c1_s4 cube 0), 120 s cap: `s VERIFIED`. | Same as above. |
| `probe_l4_pos24` | `probe_l4_pos24.log`, `probe_l4_pos24/` | First positive y4 child of cubes 0 and 1: 0/24, all timeouts. | EXPLORED |

The positive y4 siblings stay open, so no level-3 cube 0 or 1 is closed by these runs.
