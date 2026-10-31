# Path 43. Cutting planes on the one-point systems at K-degree 1

Date: 2026-10-31. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).
Mac only, `nice -n 10`. No ssh. Scratch: `~/conway_scratch/cutting_planes_20261031/`.

## Short answer

RoundingSat failed the k3 negative control. On the raw class-0 OPB, with no parity reduction and no proof log, the wrapper killed it at 2001.1 s wall (peak 605 MB, exit -9). There is no `s` line. The last complete conflict line is 436,000. The solver's own limit of 1800 s is CPU time and had not fired.

`s TIMELIMIT` on $\Gamma_3$ and on the target classes carries no information. The solver did not find a cut that is already known, so a time limit on a larger system is not evidence that the system is hard, and it is not evidence that a point exists.

The separator did refute k3. All 11 classes have the known $\{0,1/2\}$ cut: 51 rows (orbit 27, A 12, B 12), every coefficient even, right-hand side 63. `verify_cert.py` accepted the integer sum on every class, including class 8. `controls/summary.json` records `"k3": false` for a different reason. The script set `control_ok` only when the LP status was 0 and a second LP with the cut was infeasible. Class 8 is already LP-infeasible, from one C4 row at $(12,12)$ with right-hand side $-1$, so the script never reached that second LP and wrote `false`. The certificate on class 8 is the same 51-row sum, and the independent check returned verified. The flag is a script check on class 8. It is not a failed certificate.

No untwisted $(5,1)$ class was refuted by the $\{0,1/2\}$ rounds or by the mod-3 and mod-4 cuts that were inserted afterwards. Class 12 is twisted. It is already excluded by `Z2Twist.no_twist` (PROVED (choice-free), axioms `[propext, Quot.sound]`). The one C4 row with right-hand side $-1$ found here is that exclusion seen again in the LP. It removes nothing new.

No untwisted class returned `s UNSATISFIABLE`. Classes 0, 181, 245, 153 and 141 all returned `s TIMELIMIT`; the last two were added by the advisor from the logs after the sequence finished (2026-10-31 19:41). Twisted class 12 returned `s UNSATISFIABLE` with 0 conflicts, and VeriPB verified the proof. That is the known C4 row again.

Lead 3 is closed at this depth. None of r00–r07 is removed. hZ2 stays PENDING. The class-181 lift-and-project was not run. It is optional.

## Controls

Logs and JSON: `controls/`. The control job ran under `bounded.py` for 926.5 s wall, peak 916 MB.

**k3, separator.** GF(2) elimination finds the 51-row cut after the LP is solved. That search is the cut. It is not a reduction applied to the OPB before RoundingSat. On classes 0–7, 9 and 10 the LP is feasible (residual about $10^{-13}$, 207 to 216 fractional variables) and `floor(α/2) x ≤ 31` makes HiGHS report infeasible in 0.5 to 2.7 s. Wall times inside `run_rounds` are 1.6 to 6.0 s per class. Class 8, as above, stops at the negative C4 row (nnz 480, minimum coefficient 1) in 1.63 s, with the 51-row certificate still verified.

**Encoding.** Class 0 matches note 37 §7.4: 48,000 variables, 379 rows, GF(2) rank 245, LP status 0. The OPB roundtrip matches `optsys.py` (9,096,350 bytes in the control export). Block type AAAAA, $f_e = 0$.

**$\Gamma_3$, separator.** Involution 0, anchor 2, the control's own option plus 50 random options per orbit (seed 1): 4,590 variables, 1,072 rows. The known point violates 0 rows. Thirty random $\{0,1/2\}$ combinations are satisfied. The LP is feasible in 7.65 s. Twelve sampled cuts are satisfied by the point (slack $-11$ to $-18$). The re-solve after eight cuts hit the 600 s LP limit (status 1). That is not an infeasibility claim. `control_ok` for Gamma3 is true.

## Cut rounds on the six named classes

Each system has 48,000 variables and 379 rows. Weight 0 in the $\{0,1/2\}$ coset is exhaustive. The other cuts are a 4096-draw sample, because the projected dimension is about 230 to 244. Six rounds were added and the LP was re-solved after each round. Mod 3 is consistent (rank 255) and mod 4 is consistent (245 unit pivots, 134 even rows, 102 zero rows) on all six. The mod-3 and mod-4 pair cuts were scored in the first pass and not inserted. A second pass (`modk/`) inserted `floor(α/k)` cuts for classes 0, 181, 153 and 141. Class 245 had no pair hit in the 30 s sweep. The sweep is incomplete and the vertex is not unique, because the objective is zero.

| class | $f_e$ | method | result | time | certificate |
|---:|---:|---|---|---:|---|
| 0 | 0 | $\{0,1/2\}$, 6 rounds, then mod-3/4 cuts | LP feasible, 245 fractional throughout | 255 s, then 70 s | none |
| 181 | 0 | same | LP feasible, 240 fractional | 229 s, then 70 s | none |
| 245 | 5 | $\{0,1/2\}$, 6 rounds | LP feasible, 245 fractional. Weight-0 cuts appeared and did not refute | 229 s | none |
| 153 | 0 | same as class 0 | LP feasible, 249 fractional | 193 s, then 72 s | none |
| 141 | 1 | same as class 0 | LP feasible, 251 fractional | 178 s, then 73 s | none |
| 12 | 0 | LP plus one row | infeasible, C4 $(12,12)$, rhs $-1$, nnz 2550 | 31 s | the row. Already `Z2Twist.no_twist` |

Types: 0 is AAAAA, 181 is BBBBB, 245, 153 and 141 are ZZZZZ, 12 is AAZZZ and twisted. These $f_e$ values match note 37 §7.7 and note 38.

## RoundingSat

Commit `d4edbf7`, Release, SoPlex off. Binary `~/conway_scratch/tools/roundingsat/build/roundingsat`. VeriPB 2.3.0 (commit `b0d55dc`) in `~/conway_scratch/venv_cp`. The smoke instance $2x_1 = 1$ gave `s VERIFIED UNSATISFIABLE`.

A proof log on k3 class 0 reached 440 MB in about two minutes with no verdict and was deleted. The 2001 s run above had no proof log. That is the negative control, and it failed.

| system | solver line | wall | conflicts | what it means |
|---|---|---:|---:|---|
| k3 class 0 | none (killed at the wrapper) | 2001 s | 436,000 | failed the negative control |
| $\Gamma_3$ reduced | `s TIMELIMIT` | 1823 s | 2,094,858 | no information |
| class 0 | `s TIMELIMIT` | 1840 s | 235,035 | no information |
| class 181 | `s TIMELIMIT` | 2203 s | 274,693 | no information |
| class 245 | `s TIMELIMIT` | 2407 s | 144,792 | no information |
| class 153 | `s TIMELIMIT` | 1958 s | 221,867 | no information |
| class 141 | `s TIMELIMIT` | 1893 s | 215,680 | no information |
| class 12 (twisted) | `s UNSATISFIABLE`, 0 conflicts; VeriPB 2.3.0 `s VERIFIED UNSATISFIABLE` (3.4 MB proof) | 2.1 s | 0 | the C4 row of `Z2Twist.no_twist`, found again; removes nothing |

$\Gamma_3$ did not report unsatisfiable and did not print a solution. The separator control is the one that says the known point survives the cuts.

## Status

| item | state |
|---|---|
| k3, 51-row cut, 11 classes, `verify_cert.py` | **EXPLORED**. Checked integer certificate. Not Lean, and not a RoundingSat proof |
| `"k3": false` in `controls/summary.json` | script check on class 8. Certificate verified |
| class 0 encoding against `optsys.py` and note 37 §7.4 | **EXPLORED**, match |
| $\Gamma_3$ separator, cuts against the known point | **EXPLORED**. Point satisfies the cuts. LP stayed feasible |
| $\{0,1/2\}$ and mod-$k$ rounds, classes 0, 181, 245, 153, 141 | **EXPLORED**. LP stayed feasible |
| class 12, one C4 row | already `Z2Twist.no_twist`, **PROVED (choice-free)**, axioms `[propext, Quot.sound]` |
| RoundingSat on k3 | failed the negative control. No certificate |
| RoundingSat `s TIMELIMIT` on $\Gamma_3$ and the targets | no information |
| class-181 lift-and-project | not run. Optional |
| 299 untwisted classes | not run |
| hZ2, even-block law, r00–r07 | **PENDING**. None removed. Lead 3 closed at this depth |

## What was not done

The 299 untwisted classes. Lean. A VeriPB check of a k3 refutation, because RoundingSat did not produce one. The class-181 lift. It is optional, and this note does not treat it as open work required to close the lead.
