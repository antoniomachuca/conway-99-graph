# Note 73: Idea 3 — CD08 exact minimal-idempotent search, residual stars, and Bareiss verification, state on 2026-11-20

This note continues Note 72 (continuous SDP/RLT and BPR17 relaxations closed) and Note 71. It records the Phase 2 discrete spectral search (**Idea 3**) and its three follow-up tracks (**Track A**, **Track B**, **Track C**) carried out on 2026-11-19 and 2026-11-20.

**Strict taxonomy (`AGENTS.md` §2):**
- All C++, Python, and Bareiss-verified searches, catalog enumerations, Knuth tree estimates, and Kissat 3-cube tests below lack Lean 4 or DRAT certificates and are **EXPLORED**.
- Only the Lean 4 theorems in Track C's scratch module `CD08IdempotentTest.lean` (being integrated on branch `feat/lean-cd08-idempotents`) with verified `#print axioms` $\subseteq [\text{propext}, \text{Quot.sound}]$ are **PROVED (choice-free)**.
- **Open K-types `r00–r03`, `r05` (running), and `r07` remain PENDING.** **`r04` ($C_3$) and `r06` ($P_2 + P_3$) are computationally exhausted (`0` survivors, EXPLORED), but remain PENDING for formal `hZ2` closure until Lean or DRAT certified.** **`hZ2` remains PENDING.**
- **Strict independence from Djematene Dj2 §3:** nothing in Idea 3 or Tracks A–C uses odd eigenlattices, 7-adic forms, or Borcherds rank-24 arguments.

---

## 1. Method: exact integer CD08 idempotents, residual stars, and Bareiss fallback

Idea 1 and Idea 2 failed Gate 0 because continuous SDP relaxations placed fractional mass at `agree = 1.5` (`q2`) or symmetrized away the signed odd block `S -> 0` (`kdeg3`). Idea 3 returns to exact discrete search over integer `(Q, S)` entries with $Q_{xy} \in \{0,1,2\}$, $S_{xy} \in \{0, \pm 1\}$, $|S_{xy}| = [Q_{xy}=1]$, enforced orbit-by-orbit with four exact tools:

1. **Exact integer minimal-idempotent projectors (`CD08`, $m=7$, 42 orbits).** From `idea2/srg_params.py` ($v=99, k=14, r=3, s=-4, r-s=7, c_s=-1/7, c_r=1/7$), clearing denominators (`scales = [28, 14, 21, 105]`) yields four symmetric integer matrices satisfying $M_t^2 = c_t M_t$ and $\operatorname{tr}(M_t) = c_t \cdot \text{rk}_{\max,t}$:
   - $M_{sS} = 28 E_{s,S} = 12 I - G - 4 S$: $M_{sS}^2 = 28 M_{sS}$, $\operatorname{tr} = 420 = 28 \cdot 15$, $\operatorname{rank} \le 15$.
   - $M_{sQ} = 14 E_{s,Q} = 6 I + J - M_q - 2 Q$: $M_{sQ}^2 = 14 M_{sQ}$, $\operatorname{tr} = 210 = 14 \cdot 15$, $\operatorname{rank} \le 15$.
   - $M_{rS} = 21 E_{r,S} = 12 I - G + 3 S$: $M_{rS}^2 = 21 M_{rS}$, $\operatorname{tr} = 420 = 21 \cdot 20$, $\operatorname{rank} \le 20$.
   - $M_{rQ} = 105 E_{r,Q} = 60 I - 4 J - 3 M_q + 15 Q$: $M_{rQ}^2 = 105 M_{rQ}$, $\operatorname{tr} = 2100 = 105 \cdot 20$, $\operatorname{rank} \le 20$.
   Every principal submatrix $M_t|_I$ must be positive semidefinite with $\operatorname{rank}(M_t|_I) \le \text{rk}_{\max,t}$.
2. **Residual stars $R_e$ and `(Ue)/(So)` laws.** For any edge $e$, let $R_e$ be the non-$K$ orbits incident to $e$ ($|R_e| = 12 - 2\deg_K(e)$). Since $K$-edges on $e$ take $Q=0$ toward $R_e$, $(Q|_{R_e, R_e}, S|_{R_e, R_e})$ is an exact 2-regular even-cycle signed graph ($\sum_{w \in R_e} Q_{xw} = 2$, $\sum_{w \in R_e} g_{ew} S_{xw} = 0$, $Q_{x,x^1} \le 1$ when $K$ is exact) with no odd $1$-cycles. Cross-star rows satisfy $\sum_{w \in e} Q_{xw} = 4 - 2 E_{ex}$ and $\sum_{w \in e} g_{ew} S_{xw} = 0$.
3. **Partial `(U)/(S)` pair bounds and $m=7$ `S1`.** For every placed pair $(x,y)$, $\delta_Q = 4 - M_{q,xy} - Q_{xy} - \sum_{w \in I} Q_{xw} Q_{yw} \ge 0$, $|G_{xy} + S_{xy} + \sum_{w \in I} S_{xw} S_{yw}| \le \delta_Q$, with matching parity mod 2. At $m=7$, lemma `S1` (`Z2TwoTwin.sB_oneK`) gives $Q_{x,\operatorname{lo}(e')} + Q_{x,\operatorname{hi}(e')} = 1$ for $e' \in K$ disjoint from $x$ ($\le 1$ at $m=11$).
4. **Fraction-free Bareiss verification (`exact_bareiss.hpp`, `exact512.hpp`).** Fast search uses floating-point incremental `LDL^T`, but every marginal rejection with normalized margin $< 2 \times 10^{-3}$ (`BAREISS_THRESH = 2e-3`) — and in `engine.cpp` also every gray-band acceptance in $(10^{-9}, 10^{-6}]$ plus $1/500$ sampled trusted rejections — is re-decided in exact 256-bit (`Int256`) or 512-bit (`ex::U`) integer Bareiss arithmetic.

---

## 2. Coordinator Phase 2: Gate 0 and `r04` ($C_3$) exhaustion (EXPLORED)

Sources: `/Users/antoniomachuca/.gemini/antigravity-cli/brain/b45b01b3-103e-4fa4-a34c-85aa43b1e421/scratch/` (`idea3_core.py`, `exact_bareiss.hpp`, `cd08_engine_exact.cpp`, `test_bareiss_q2_exact.py`, `verify_r04_1082_vs_bruteforce.py`, `test_phase2_disjoint_fixed.py`) and `../.system_generated/tasks/task-{2169,2184,2194,2245,2247,2290,2308,2320,2328}.log`.

| Check / Run | Scope & Parameters | Outcome | Status |
|---|---|---|---|
| `idea3_core.py` Gate 0 | All `363/363` `q0_ctl.pkl` controls (`Paley9`, `BvLS`, `Gamma'`, `Gamma3`, `Gamma4`) | `363/363` pass star `(Ue)/(So)`, partial `(U)+(S)` pair bound + parity, and 60 random signed group actions | EXPLORED |
| `test_bareiss_q2_exact.py` | Negative control `q2` (`16 x 16` $M_{rQ}$, $\operatorname{rank} \le 20$), Python exact int Bareiss | `256/256` patterns refuted with zero floating-point arithmetic | EXPLORED |
| `run_phase2_r04_r0_enum.py` (`task-2184.log`) & `run_phase2_r04_exhaustive.py` (`task-2194.log`) | `r04` ($C_3$, $K=\{(0,1),(0,2),(1,2)\}$): $B_K(6) \cup R_0(8)$ under $\operatorname{Stab}(r04, \text{edge } 0)$ (order `6,144`) | `4,803` raw 8×8 $Q_r \to 41$ canonical $Q_r \to 62$ `(Q_r, S_r)` passing `(U)+(S)`; `2,520` cross-blocks $\to 315$ canonical; `9,429` `(R_0,\text{cross}) \to 1,766` pass `(U)+(S) \to$ **`1,082`** pass CD08 (`r04_1082.pkl`, `24.77 s` / `25.07 s`) | EXPLORED |
| `verify_r04_1082_vs_bruteforce.py` (`task-2245.log`) | Independent cycle/weight-2 count of 8×8 $Q_r$ + raw unreduced `2,520` sweep on $R_0$ classes `0, 20, 61` | Independent $Q_r$ count `4,803 == 4,803`; `464/464`, `408/408`, and `152/152` raw survivors all found in `r04_1082.pkl` modulo $\operatorname{Stab}(r04, \text{edge } 0)$ | EXPLORED |
| `cd08_engine_exact --test-bareiss` (`task-2290.log`) | Exact 256-bit Bareiss audit of all `1,082` 14-orbit blocks of `cpp_r04.txt` | `exact_ok = 1082`, `exact_fail = 0`, `max_LDL_recon_err = 6.39e-14` (`0.11 s`) | EXPLORED |
| Block-0 Python cross-check (`task-2320.log`, `task-2328.log`) | Independent Python `eigvalsh` DFS on block 0 (`39.32 s`) audited by Python int Bareiss | Python `eigvalsh` yielded `128` depth-2 nodes (`[104, 7204, 128, 0, ...]`); exact Bareiss found `exact_bareiss_ok = 124`, catching `4` Python float false passes `(0, 3, 16)` | EXPLORED |
| **`cd08_engine_exact --r04`** (`task-2308.log`) | Exhaustive zero-cap DFS on `1,082/1,082` `r04` blocks extending $R_1$ (`14 -> 22` orbits), 8 threads, `BAREISS_THRESH = 2e-3` (printed as `0.00` by `%.2f` format) | **`0` survivors at 22 orbits** in `568.14 s`; killed at 15 orbits: `26`; max orbits reached: `19`; nodes `d=0..8`: `[181273, 17487592, 174189, 4032, 12, 0, 0, 0, 0]` (`17,847,098` total); `bareiss_calls = confirmed_invalid = 62,585,203`; `min_fast_margin = 2.000e-03`; `FLOAT_FALSE_PRUNES_RECOVERED = 0` | **EXPLORED** |

Note: `r04` had no disjoint $K$-edges, so `Q_bk = diag([[0,2],[2,0]]*3), S_bk = 0` is exact there (`Gamma3`/`Gamma4` positive control on 5 real $C_3$ triangles confirmed). Once `test_phase2_disjoint_fixed.py` fixed the disjoint-$K$-edge `Q_bk` bug (`452` nonzero pairs on `Gamma3`/`Gamma4`), preliminary Python Knuth runs (`task-2169.log`) confirmed `r06` (`3` canonical $B_K$), `r05` (`2`), `r07` (`3`), and `r02` (`1`), motivating Tracks A–C.

---

## 3. Track A (`scratch/worker_A/`): `kdeg3`, `r06` completed, `r05` in progress (EXPLORED)

Sources: `scratch/worker_A/REPORT_A.md`, `exact512.hpp`, `engine.cpp`, and `logs/*`.

Engine `engine.cpp` adds exact 512-bit Bareiss (`exact512.hpp`, aborting on overflow/inexact division), gray-band exact re-checks (`ZERO = 1e-9`, `TOL = 1e-6`, `THRESH = 2e-3`, switching to exact mode on pivot growth), verified kernel-vector filtering (mod $2^{61}-1$, checked in `int128` via $Mu=0$), dynamic MRV (`ENG_DYN`), partial-Schur pruning (`ENG_PSCHUR`, margin $\ge 2\times 10^{-3}$), and `1/500` random audit of trusted rejections.

### 3.1 Gate 0 and catalog audits (EXPLORED)
- **Positive controls (`pc_trace_all*.log`, `pc_identities.log`):** All `354` $m=11$ records (`BvLS` 243, `Gamma4` 81, `Gamma3` 27, `Gamma'` 3) pass `46` orbits with `0` failures in v1, v2, and v3. Star identities and residual-star 2-regularity hold on all `428,340` `(record, edge, orbit)` triples; $m=7$ $g$-sign assertions pass (`g[1, lo(0,1)] = +1`, `g[1, hi(0,1)] = -1`, `g[1, (1,j)] = +1` for $j \ge 2$); $m=11$ `S1` mass distribution is `{0: 599832, 1: 599832}` across `2,072,304` $P_4$ paths in $K$. Own signed orbit action agrees with `idea3_core.signed_orbit_action` on `200` random group elements ($m=7, 11$).
- **Depth-0 symmetry check (`d0_orbit_check.log`):** Engine canonical `d=0` counts match Python brute-force group orbits and sets are closed under the group: `kdeg3` block 0 (`|d0 group| = 64`, `128` cols $\to 5$ orbits), `kdeg3` block 13 (`384`, `96` $\to 1$ orbit), `r06` block 0 (`2`, `51` $\to 51$ orbits).
- **`kdeg3` 12-orbit regeneration and Python cross-check (`kdeg3_regen12.log`, `kdeg3_canon12.log`, `kdeg3_pycheck_class0.log`):** `engine` regenerates `195` raw 12-orbit configurations (all exact-confirmed) collapsing under $G_0$ (order `4,608`) to `14` canonical classes, identical to the reference. On block 0, independent Python brute force + Python-int Bareiss matches bit-for-bit: depth 0 `128 == 128` (`295 s`), depth 1 parents `#82, #38, #101` give `98 == 98` (`426 s`), `102 == 102` (`350 s`), `102 == 102` (`416 s`).
- **`r05` / `r06` catalog audits (`r0506_audit_{a,b}.log`, `r0{5,6}_audit_c.log`, `r0{5,6}_audit_extra.log`):**
  - `(a)` $B_K$ regenerated: `r05` `8` raw $\to 2$ classes (`|Stab(K)| = 1,536`); `r06` `64` raw $\to 3$ classes (`|Stab(K)| = 1,024`); equal to reference.
  - `(b)` Unreduced raw $R_1$ completions (no symmetry): `r05` `681,960` (`cand = 7,603,914`, `bareiss = 29,916`), `r06` `171,096` (`cand = 1,330,677`, `bareiss = 5,632`). `0` engine states are missing from the catalog orbits (`721,320` for `r05`; `190,552` for `r06`). The catalogs retain `410` (`r05`, `39,360` orbit states) and `949` (`r06`, `19,456` orbit states) invalid entries violating a partial star bound (`rules_ok`: `7,382/7,792` and `8,254/9,203`); keeping supersets is harmless for completeness.
  - `(c)` Exact Python-int Bareiss passes on `7,792/7,792` (`r05`, `12 s`) and `9,203/9,203` (`r06`, `16 s`) blocks (`0` failures).

### 3.2 Exhaustive searches: `r06` completed, `kdeg3` and `r05` running (EXPLORED)
- **`r06` ($P_2 + P_3$, $K=\{(0,1),(1,2),(3,4)\}$) via $R_5$ — COMPLETED (EXPLORED):**
  - Star selection on 60 random blocks (`r0506_star_sizing.log`, `r06_s5_sample.log`): `R_0` took `53 s`, `R_3` `85 s`, `R_5` `33 s` (`32.9 s`, `0` survivors). Block-0 Python cross-check (`r06_s5_block0_pycheck.log`): depth 0 `51 == 51` (`171 s`), depth 1 three parents `14 == 14` (`563 s`), `37 == 37` (`363 s`), `17 == 17` (`341 s`).
  - Full run (`logs/r06_s5_run.log`, 1 thread, `4,796.5 s`, `n0=14, |X|=10`): **`9,203/9,203` blocks exhausted, `0` survivors at 24 orbits.** Nodes by depth: `[974340, 14180897, 3900, 0, ...]`. `cand = 432,050,478`, `trusted_rej = 87,228,303` (`min margin 2.000e-03`), `bareiss_calls = 11,714,225 = confirmed_invalid`, `float_false_prunes_recovered = 0`, `gray = 2,822` (`gray_rej = 1,633`, `gray_pivot = 1,189`, `exact_mode_calls = 433`), random audit `174,457` trusted rejections re-checked (`0` disagreements).
- **`r05` ($P_4$, $K=\{(0,1),(1,2),(2,3)\}$) via $R_2$ — IN PROGRESS (EXPLORED, partial; `r05` remains PENDING):**
  - Star sample (`r05_s2_sample.log`, 60 blocks): `100.6 s`, `0` survivors. Block-0 Python cross-check (`r05_s2_block0_pycheck.log`): depth 0 `48 == 48` (`134 s`), depth 1 `32 == 32` (`462 s`), `34 == 34` (`369 s`), `25 == 25` (`387 s`).
  - Live snapshot at `2026-11-20 00:47:53 CET` (`r0506/r05_s2_run.units` and `logs/r05_s2_run.log`): `578/7,792` units completed (`0` survivors); last logged checkpoint `550/7,792` units at `571.3 s` (`surv=0, cand=61,937,297, bareiss=1,752,610, recovered=0`), resumable on 1 thread (estimated ~3.6 h total in `REPORT_A.md`).
- **`kdeg3` $R_1$ — IN PROGRESS (EXPLORED, partial):**
  - Class 13 probe (`kdeg3_r1probe.log`, old engine, 3 threads, `400/400` units, `253.2 s`): `0` survivors at 22 orbits, `cand = 38,776,098`, `bareiss_calls = 253,434 = confirmed_invalid`, `0` recovered.
  - Full run `kdeg3/r1d` (`engine_kdeg3_v4`, 2 threads): live snapshot at `2026-11-20 00:47:53 CET` shows **`190/420`** units completed in `kdeg3/r1d.units` (`0` survivors across all 190 units; blocks 0–5 complete, block 6 active, resumable; `100/420` log checkpoint was at `9,892.6 s` with `cand = 11,492,865,354, bareiss = 55,210,994, recovered = 0`). Remaining units are estimated at ~3–5 h in `REPORT_A.md`.
- **Caveat (Track A):** Trusted float rejections (`margin >= 2e-3`) and `ENG_PSCHUR` prunes are covered by the margin rule and `1/500` exact audit, not individual Bareiss proofs; `m=7` runs assume `S1` (`Z2TwoTwin.sB_oneK`), and `kdeg3` is a negative control via **Theorem P′** (`Conway/Z2Q0Deg3.lean`, `no_kdeg3_edge0`, degree $\ge 3$, on `.worktrees/hz2-cubes`, distinct from Theorem P in `Conway/Z2NoTwinEdge.lean`).

---

## 4. Track B (`scratch/worker_B/`): Sparse K-types `r02, r03, r01, r00` (EXPLORED, all 4 PENDING)

Sources: `scratch/worker_B/REPORT_B.md`, `gate0_full.log`, `brute_r01.log`, `r00_cat.out`, `audit_knuth.out`, `r03_big.out`, `r02_b.out`, `r02_mrv.out`, `r02_orders.out`, `r01.out`, `cat_r01_r00.log`.

- **Gate 0 (`gate0_full.log`):** `1,089/1,089` prefix replays (`363` `q0_ctl.pkl` controls $\times 3$ orderings: `random`, `stars`, `stars_lohi`) pass `C0–C7 + L3–L5` with `0` failures (`784.2 s`). `1,188/1,188` residual stars match on $\Gamma_3, \Gamma_4$. Disjoint $K$-pair blocks on $\Gamma_3/\Gamma_4$ ($m=11$): `972` permutation, `972` zero, `27,108` single-1. `0` float/exact disagreements across all catalogs.
- **Estimator audit (`audit_knuth.out`):** Unbiased zero-cap Knuth estimator $T = 1 + C(1 + b_1 + b_1 b_2 + \dots)$ verified against exact DFS on three `r02` subtrees: `51,278` exact vs `50,621.7 ± 1,297.9` (400 walks); `42,660` vs `40,672.6 ± 1,047.2` (400 walks); `40` vs `40.0 ± 0.0` (1,000 walks).

| K-type | Base Block | Labelled Count | Canonical Classes | Best Knuth Tree Estimate (EXPLORED) | Wall & Reachability |
|---|---|---|---|---|---|
| **`r02`** ($P_3$) | $B_K(4) \cup R_1(8)$ (`Stab` 6,144) | `9,420` (brute force `9,420 = 9,420 = 9,420`) | **`62`** | **`1.089e10`** (s.e. `1.98e9`, med `2.854e9`, `d=0` stab. `7.47x`); `5.734e10` full depth; `4.863e10` + `L3–L5`; `5.564e10` MRV; `6.149e10` full MRV | `297/300` (`149/150` `O1sym`) die at 17th orbit (`M_sS` rank 15 wall). `~10^13` row checks; C++ threshold (`<= 10^8`) not met. **PENDING.** |
| **`r03`** ($2P_2$) | $B_K(4)$ | `8` signed perms (all pass) | **`1`** (ranks `(4,2,4,4)`) | **`3.114e11`** (s.e. `3.96e10`, med `3.156e7`, decomp `(b)` + `L3–L5`, 5,000 walks); `3.532e11` without `L3–L5`; `6.744e15` lo/hi; `9.473e14` decomp `(a)` | `4,749/5,000` die inside $R_0$ without `L3–L5`; with `L3–L5`, `2,028/5,000` reach the 17-orbit wall (`7`–`8` reach 18 orbits). Not reachable. **PENDING.** |
| **`r01`** ($P_2$) | $B_K(2) \cup R_0(10)$ (`Stab` 15,360) | `788,544` (`brute_r01.log` exact match, `769.2 s`) | **`329`** | **`6.774e11`** (`+L3–L5`, s.e. `1.05e11`, med `1.628e11`); `1.104e12` base; `1.922e12` lo/hi | `297/300` (base) die at 17th orbit. Not reachable. **PENDING.** |
| **`r00`** ($\emptyset$) | $R_0(12)$ (`Stab` 92,160) | `97,742,440` (orbit-stab sum) | **`2,903`** (`2,523.5 s`, no brute-force check) | **`3.090e13`** (s.e. `4.68e12`, med `4.971e12`, max `8.522e14`, 300 walks, `159 s`); unreduced empty-start `7.9e15` (20k walks) | CD08 kills `19,889/20,000` inside $R_0$ (orbits 9–11); survivors (`297/300` from base) hit the 17-orbit wall. Not reachable. **PENDING.** |

- **The rank-15 `M_sS` wall:** Across `r02`, `r01`, `r03`, and post-$R_0$ `r00`, $\operatorname{rank}(M_{sS})$ grows by $+1$ per orbit up to rank `15` at `16` orbits. On `r02`, `600` sampled rejections at the 17th orbit re-checked in exact rational arithmetic (`wb_exact.py`) gave **`466` not PSD ($M_{sS}$)**, **`134` rank $16 > 15$**, and **`0` exact accepts**. Tree size is governed by the count of consistent 16-orbit partial systems.
- **Lever verdicts:** `d=0` stabilizer reduction (`7.47x` on `r02`) and mates-adjacent ordering (`2x` on `r02`/`r01`, `2e4x` on `r03` vs lo/hi) matter; `L3–L5` (partial `(So)`, edge supply, pair supply) reduce `r03` variance (`5x`) with `< 1.6x` mean shift; `MRV` and full forward checking fail to kill 16-orbit states early (`6.149e10` vs `5.734e10`); binary lift $X_\pm = (Q \pm S)/2 \in \{0,1\}$ is algebraically equivalent to `C0` + `(U)⊕(S)` + CD08 block diagonalization (no new constraint).

---

## 5. Track C (`scratch/worker_C/`): Lean 4 certification and SAT comparison

Sources: `scratch/worker_C/REPORT_C.md`, `CD08IdempotentTest.lean`, `CD08IdempotentTest.out`, `R04KernelBench.lean`, `R04KernelBench.out`, `run_b0_2.log`, `run_full.log`, `kissat_b*.log`, `kissat_nocut_b*.log`.

### 5.1 Lean 4 choice-free CD08 proofs (`CD08IdempotentTest.lean`, PROVED (choice-free))
Executed via `lake env lean -M1536 -j1 CD08IdempotentTest.lean`: `EXIT 0`, `0` errors, `0` `sorry`, `114.86 s` wall (`60.78 s` user), max RSS `1.18 GB` (`1,179,353,088` bytes; 6 unused-variable warnings in scratch, cleaned during integration on branch `feat/lean-cd08-idempotents`).
- **`psd_contra` (`[propext, Quot.sound]`):** From `Symm M`, `Idem M c` ($M^2 = c M$), `0 < c`, and `quad M I v < 0`, derives `False` via $c \cdot v^T M_I v = \|M v\|^2 \ge 0$.
- **`rank_contra` (`[propext, Quot.sound]`):** From `Symm M`, `Idem M c`, `0 < c`, $\operatorname{tr}(M) = c \cdot r$, $|I| = r + 1$, symmetric $W$, $D > 0$, and $M_I W = D \cdot \operatorname{Id}$, puts $N = D \cdot M - B W B^T$ and derives $0 \le \operatorname{tr}(c D N) = -(c D)^2 < 0$.
- **Concrete $m=7$ identities (`idem_*`, `tr_*`, `no_sys_of_psd_*`, `no_sys_of_rank_*`, all `[propext, Quot.sound]`):** Derived from `QuotientSystem` via `lc_idem` for all four matrices $M_{sS}, M_{sQ}, M_{rS}, M_{rQ}$.
- **Negative control `no_q2` (`q2_chunk0`: `[propext]`; `q2_check`, `no_q2`: `[propext, Quot.sound]`):** Checks `256/256` explicit $Q$-patterns on orbits `0..15` (`q2_witness.py`: exact rationals, all `256` fail PSD on $M_{rQ}$, `24.8 s`, $\max|v|=19,852$, $v^T M v \in [-607597200, -249480]$) split into 16 chunk theorems of 16 witnesses (a single `decide +kernel` over all 256 hit `(kernel) excessive memory consumption` under `-M1536`). **Scope caveat:** `no_q2` refutes the 256 explicit `Q`-patterns on orbits `0..15`; the covering step showing every `q2` system restricts to one of them is not formalized (`q2` is already excluded in the repo by `Z2TwoTwin.noTwoTwin`).

### 5.2 Arch 1 (`r04` Lean certificate tree) vs Arch 2 (cubes + SAT/DRAT)
- **Instrumentation (`cd08_engine_instr.cpp`, `run_b0_2.log`, EXPLORED):** Blocks `[0, 2)` (`1.58 s` real, 2 threads) ran `1,877,718` LDL pushes and `1,860,674` prunes: PSD-type (`ker + psd`) = `68.6%` (`1,276,010`), rank-type = `30.3%` (`563,430`, all on $M_{sS}$ rank 15), Bareiss-confirmed marginal = `1.1%` (`21,234`: `21,200` on `m=0`, `34` on `m=2`). Full run (`run_full.log`) was stopped at `29m 56s` at `300/1,082` (`9,713,867` Bareiss calls, `0` float false prunes) to free CPU.
- **Arch 1 kernel benchmark (`R04KernelBench.lean`, `R04KernelBench.out`):** `1,000` real depth-1 `r04` PSD witnesses (`647` $M_{sQ}$, `353` $M_{sS}$; $|v| \le 21$ bits, median 10 bits, median 9 nonzero entries of 15) tested with literal 15×15 `A` in 20 chunks of 50 (`wchk0` axioms `[propext]`): `160.71 s` user CPU (`672.53 s` wall under shared load, max RSS `1.59 GB`), ~`0.16 s` CPU (`0.28 s` wall) per witness. Extrapolated to `1e9–3e9` uncompacted leaf witnesses: **`5–15 CPU-years`** (`1.6e8–4.8e8` CPU-s) and `50–200 GB` PSD + `0.3–1 TB` rank witnesses, plus missing Lean proofs for combinatorial filters, stabilizer coverage (`1,082` vs `~20M`), and $(Q, S) \to A$ derivation. Uncompacted Arch 1 is infeasible without per-pattern/support-of-$v$ compression.
- **Arch 2 3-cube test on `cnfZ2K` (`kissat_b*.log`, `kissat_nocut_b*.log`, EXPLORED):** Fixing `182` $X$-literals for canonical `r04` blocks `0, 541, 1081` (`p cnf 963144 1910800` with `cut_tail_v2`, `1898158` without; `kissat` 4.0.4 `--time=10`, no DRAT):
  - With `cut_tail_v2`: `b0` `s UNSATISFIABLE` (`1` conflict, `0.66 s` real), `b541` `s UNSATISFIABLE` (`1` conflict, `0.59 s` real), `b1081` `s UNKNOWN` (`3,052` conflicts, `10.09 s` real).
  - Without `cut_tail_v2`: `b0` `s UNKNOWN` (`3,045` conflicts), `b541` `s UNKNOWN` (`3,009` conflicts), `b1081` `s UNKNOWN` (`2,101` conflicts).
  - **Incompatibility:** The 1-conflict refutations are artifacts of `cut_tail_v2`. Python's canonical representative under $\operatorname{Stab}(r04, \text{edge } 0)$ generally differs from the representative kept by `cut_tail_v2`, so feeding `1,082` Python canonical cubes onto `cnfZ2K + cut_tail_v2` would refute non-canonical representatives and leave true solutions uncovered. Arch 2 requires generating 14-orbit cubes canonical under `cut_tail_v2` order (option a) or cubing without symmetry cuts (`~20M` leaves, option b), then triaging CDCL difficulty.

---

## 6. Bugs caught and fixed during development

1. **Disjoint-$K$-edge `Q_bk = 0` bug (`test_phase2_minbranch.py` $\to$ `test_phase2_disjoint_fixed.py`):** Early scripts initialized $Q|_{B_K, B_K} = \operatorname{diag}(\begin{smallmatrix}0&2\\2&0\end{smallmatrix})$ and $S|_{B_K, B_K} = 0$ for every $K$-type. That holds only when all $K$-edges pairwise meet (`r04` $C_3$, `kdeg3` $K_{1,3}$). At $m=7$, lemma `S1` forces $Q[e_1, e_2]$ for disjoint $e_1, e_2 \in K$ to be a $2\times 2$ permutation matrix ($I_2$ or $\text{swap}_2$) with independent $\pm 1$ signs (8 choices per disjoint pair), never zero. Caught against `Gamma3`/`Gamma4` ($452$ nonzero disjoint pairs) and fixed in `enumerate_canonical_bk_blocks`.
2. **macOS 512 KB worker thread stack overflow (`cd08_engine.cpp` $\to$ `cd08_engine_exact.cpp`, `worker_A/engine.cpp`):** Default macOS `std::thread` stacks are 512 KB. Placing `CD08State24` (`IncrementalLDL<24> ldl[4]`) as local recursion frames overflowed worker stacks in deep DFS. Fixed by heap-allocating `std::vector<CD08State24> st_stack(10)` in `cd08_engine_exact.cpp` and setting `pthread_attr_setstacksize(&attr, 256u << 20)` (256 MB) in `worker_A/engine.cpp`.
3. **`rebuild_pivoted_from_int` (`cd08_engine_exact.cpp`):** Incremental `LDL^T` pivots in search insertion order and leaves `nxt_out` un-updated whenever `try_push` returns `false` before exact Bareiss recovers a floating-point false prune. `rebuild_pivoted_from_int` rebuilds pivoted `L, d, inv_d, piv` directly from the exact $(n+1)\times(n+1)$ integer matrix `M_int` using largest-diagonal pivoting (`max_LDL_recon_err = 6.39e-14` across all `1,082` `r04` blocks).
4. **`surv_limit = 200` silent survivor truncation (`worker_A/engine.cpp`):** `Shared::surv_limit` defaults to `200` (overridable via `ENG_SURV_LIMIT`), silently truncating `.surv` files whenever a run outputs $>200$ states. `kdeg3` `regen12` under v1 had `211` survivors (above 200); after the old-pair fix reduced `regen12` to `195 <= 200`, all `195` fit, while `r05`/`r06` raw completions bypassed `.surv` via binary `.hashes` (`SH.write_hashes`).
5. **Missing old-pair `(U)/(S)` update (`worker_A/engine_v1_nooldpair.cpp` $\to$ `engine.cpp`):** Version 1 checked `(U)/(S)` only on new pairs `(x, w)`, omitting the incremental `AQ`/`AS` update on older placed pairs `(i, j)` that gain a path through `x`. It caused no false prunes, but left missed prunes that inflated `kdeg3` 12-orbit raw blocks from `195` to `211`. Fixed via `AQ[i][j]`/`AS[i][j]` maintenance in `try_add`/`pop` and `Gen`.

---

## 7. Reproducibility commands and file inventory

All primary artifacts live outside git in `/Users/antoniomachuca/.gemini/antigravity-cli/brain/b45b01b3-103e-4fa4-a34c-85aa43b1e421/scratch/` (and `../.system_generated/tasks/`):

- **Phase 2 (root `scratch/`):** `idea3_core.py`, `exact_bareiss.hpp`, `cd08_engine_exact.cpp`, `test_bareiss_q2_exact.py`, `run_phase2_r04_r0_enum.py`, `verify_r04_1082_vs_bruteforce.py`, `test_phase2_disjoint_fixed.py`, `export_phase2_cpp_data.py`, `r04_1082.pkl`, `r05_14orb.pkl`, `r06_14orb.pkl`, `cpp_r04.txt`, `task-{2184,2194,2245,2290,2308,2320,2328}.log`.
  - Gate 0 & `q2`: `python3 idea3_core.py` and `python3 test_bareiss_q2_exact.py`.
  - `r04` Bareiss audit & exhaustive run: `./cd08_engine_exact --test-bareiss cpp_r04.txt` and `./cd08_engine_exact --r04 cpp_r04.txt`.
- **Track A (`scratch/worker_A/`):** `REPORT_A.md`, `exact512.hpp`, `engine.cpp`, `wa_common.py`, `kdeg3_export.py`, `r0506_audit.py`, `r0506_ext.py`, `logs/pc_trace_all*.log`, `logs/pc_identities.log`, `logs/kdeg3_canon12.log`, `logs/kdeg3_pycheck_class0.log`, `logs/kdeg3_r1probe.log`, `logs/r0506_audit_{a,b}.log`, `logs/r0{5,6}_audit_c.log`, `logs/r05_s2_block0_pycheck.log`, `logs/r06_s5_block0_pycheck.log`, `logs/r06_s5_run.log`, `logs/r05_s2_run.log`, `kdeg3/r1d.units`, `r0506/r05_s2_run.units`.
  - Completed `r06` $R_5$ run: `./engine_ext_v4 r0506/r06_s5.txt r0506/r06_s5_run 0 9203 1 1 0 500` (with `ENG_DYN=1 ENG_KERNEL=1 ENG_PSCHUR=1`).
- **Track B (`scratch/worker_B/`):** `REPORT_B.md`, `wb_engine.py`, `wb_exact.py`, `wb_stars.py`, `wb_knuth.py`, `run_type.py`, `run_r00_empty.py`, `gate0_full.log`, `brute_r01.log`, `r00_cat.out`, `audit_knuth.out`, `r03_big.out`, `r02_b.out`, `r02_mrv.out`, `r02_orders.out`, `r01.out`, `catalog_r0{0,1,2}.pkl`, `catalog_r03_bk.pkl`.
- **Track C (`scratch/worker_C/`):** `REPORT_C.md`, `CD08IdempotentTest.lean`, `CD08IdempotentTest.out`, `q2_witness.py`, `r04_witness_export.py`, `R04KernelBench.lean`, `R04KernelBench.out`, `cd08_engine_instr.cpp`, `run_b0_2.log`, `run_full.log`, `make_cubes.py`, `kissat_b*.log`, `kissat_nocut_b*.log`.
  - Lean check: `lake env lean -M1536 -j1 <scratch>/worker_C/CD08IdempotentTest.lean` (and integrated module on branch `feat/lean-cd08-idempotents`).
