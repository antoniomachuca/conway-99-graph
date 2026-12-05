# Note 83 — Wave 5 Audited Consolidation: `M_sS` Exact Square, Split `W15` 2-Adic/Congruence Bridge, `engine2_d1_v4`, and Two Closed Dead Ends (`266a`, `173`)

**Date:** 2026-12-05
**Branch:** `feat/aut-trivial-reduction`
**Global status of target problems:** `r00` ($K = \emptyset$), `hZ2` (no involution on Conway's 99-graph), and the `3K_2` conjecture remain **PENDING**. No paper obstruction to `r00` was found in Wave 5.

---

## 1. Executive Summary (Five-State Taxonomy)

| Track / Artifact | Result | Status (`AGENTS.md` §2) |
|---|---|---|
| Track 1A: `ConwayLattice/ConwayLattice/MsSExactSquare.lean` | Every $15\times 15$ principal minor of $M_{sS}$ satisfies $\det(M_{sS}|_{P,P}) = 2^{18}\cdot 7^{15-b}\cdot u^2$ with $b = \mathrm{rank}_{\mathbb{F}_7}(M_{sS})$ odd, hence is an exact integer square (`msS_minor_eq`, `msS_minor_isSquare`, `sylvester2_mate_M_sS_exact_sq`). 13/13 declarations. | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| Track 1B (split): `ConwayLattice/ConwayLattice/MsSHasse2Adic.lean` + `MsSHasseW15Bridge.lean` | 2-adic odd unimodular diagonalisation, `hasse2_eq_neg_one`, rational congruence $N \cong_{\mathbb{Q}} I_7 \perp M_{sS}|_{P,P}$ (corank 0: `pivot15_hasW15Data`), and nonsingular 14-to-15 pivot extension + bordered congruence $I_7 \perp M_{sS}|_{P,P} \perp \langle\det M_{sS}|_{P,P}\rangle$ (corank 1: `exists_pivot15_extension`, `pivot14_hasW15Data`). 20/20 declarations. | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| Unformalized classical Hasse–Minkowski layer | Identification of `hil2` with $(u,v)_2$, Hasse–Witt congruence invariance, $p=7$ and remaining places, and Hasse–Minkowski theorem (Serre ch. III–IV). | **PENDING** in Lean (classical) |
| Track 3: `scratch/r00_wave5_20261205/track3_e2_v4/engine2_d1_v4.cpp` | Clean-room single-file Engine 2 candidate (zero `engine1*` reads, 0 warnings, 0 FP-arith instructions in `otool -tV`, 0 FP runtime symbols in `nm -u`, 0 ASan/UBSan/LSan findings, 80/80 controls + 35/35 frames PASS, exact node parity with `bench_r4`, `--msS-exact-sq` cuts nodes and wall time on 9/9 completed `cal24` blocks). | **EXPLORED** (single engine; no dual-engine parity run yet) |
| Track 2: `scratch/r00_wave5_20261205/track2_266a_sos/` | Bounded probe of OpenAI Math Family `266a`: level-4 $W(B_m)$-invariant coupled $(Q,S)$ injective-moment + PSD relaxation. Positive controls (`m=2`, four `m=11` graphs) pass; negative controls (`m=2 K=\emptyset`, `m=3,4,5`) linearly refuted with exact `Fraction` Farkas certificates; target `m=7 kneser0_noC4` is **FEASIBLE** at level 4 with an exact rational witness (0 residual on all 2,523/3,339/6,968 equations, all 45 PSD blocks $\lambda_{\min} \ge -4.9\times 10^{-14}$ float). $(Q,S)$ coupling tightens 0 level-3 $Q$ marginals. | **EXPLORED** (dead end at 4 orbits; Family `266a` closed) |
| Track 4: `scratch/r00_wave5_20261205/track4_173_symrank/` | Bounded probe of OpenAI Math Family `173`: symbolic/generic rank, Edmonds/Tutte matching, König–Hall, and pinned $(S_o)/(U_e)$ look-ahead are uniformly saturated and $K$-blind across 363 controls and `r00` single-line blocks. | **EXPLORED** (dead end; Family `173` closed) |

---

## 2. Promoted Lean 4 Modules (PROVED, classical)

All three modules were built sequentially and audited from scratch inside `ConwayLattice/` (`scratch/r00_wave5_20261205/promoted_lean_verify.log`, zero errors, zero warnings in the promoted files, zero `sorry`):

1. **`ConwayLattice/ConwayLattice/MsSExactSquare.lean`** (448 lines):
   - Verification: `nice -n 10 lake build ConwayLattice.MsSExactSquare` (42 s, 3,727 jobs) and `nice -n 10 lake env lean -M3072 -j1 ConwayLattice/MsSExactSquare.lean` (29.15 s, 136.9 MB peak footprint).
   - Main theorems (`[propext, Classical.choice, Quot.sound]`):
     - `msS_saturated_factor`: $M_{sS} = U W U^\top$ with $V U = I_{15}$, $W(U^\top U) = 28 I_{15}$, $\det W = 2^{18}\cdot 7^{15-b}$, $\det(U^\top U) = 2^{12}\cdot 7^b$ ($b = \mathrm{rank}_{\mathbb{F}_7}(M_{sS})$).
     - `even_fifteen_sub_rank`: $15 - b$ is even (from `R13Bridge.r13_of_quotientSystem`).
     - `msS_minor_eq`, `msS_minor_isSquare`: every $15\times 15$ principal minor $\det(M_{sS}|_{P,P})$ is an exact integer square.
     - `sylvester2_mate_M_sS_exact_sq`: Sylvester mate-pair consequence for $M_{sS}$ at corank 0.
   - This discharges the Lean prerequisite cited in Note 82 §4.1 and §4.3 for `M_sS` exact-square pruning (`--msS-exact-sq`). The analogous `M_sQ` exact-square law remains **PENDING** (`b_Q`-odd not formalized in Lean).

2. **`ConwayLattice/ConwayLattice/MsSHasse2Adic.lean`** (668 lines; pure Mathlib, zero `ConwayLattice` imports):
   - Verification: `nice -n 10 lake build ConwayLattice.MsSHasse2Adic` (8.5 s, 1,786 jobs) and `nice -n 10 lake env lean -M3072 -j1 ConwayLattice/MsSHasse2Adic.lean` (7.91 s in scratch audit, 136.7 MB peak footprint).
   - Main theorems (`[propext, Classical.choice, Quot.sound]`, 13/13 declarations): `odd_unimodular_diagonalizes`, `sum_diag_of_char`, `hasse2_eq_pow`, `hasse2_eq_neg_one`, `IsCongr.trans`, `IsCongr.symm`, `IsCongr.plusI7`, `isCongr_of_det`, `isCongr_border`.

3. **`ConwayLattice/ConwayLattice/MsSHasseW15Bridge.lean`** (347 lines; imports `MsSHasse2Adic` + `MsSExactSquare`):
   - Verification: `nice -n 10 lake build ConwayLattice.MsSHasseW15Bridge` (23 s, 3,730 jobs) and `nice -n 10 lake env lean -M4096 -j1 ConwayLattice/MsSHasseW15Bridge.lean` (45.66 s, 2.36 GiB max RSS, 136.7 MB peak physical footprint).
   - Note on memory split: the original single-file draft (`scratch/r00_wave5_20261205/track1_lean_hasse/MsSHasseW15.lean`) hit `-M3072` during import (exit 134). Splitting the pure-Mathlib 2-adic/congruence core (`MsSHasse2Adic.lean`) from the 7 bridge theorems (`MsSHasseW15Bridge.lean`) plus a 2-line local `IsDomain (ZMod 2)` instance for `split_step` allowed full verification with ~137 MB physical footprint (`-M4096` needed only for mapped `.olean` RSS in the bridge module).
   - Main theorems (`[propext, Classical.choice, Quot.sound]`, 7/7 declarations): `rank22_diag_two_adic`, `rank22_integral_congr`, `rank22_congr_pivot`, `rank22_hasW15Data`, `pivot15_hasW15Data`, `exists_pivot15_extension`, `pivot14_hasW15Data`.
   - **Scope boundary (stated explicitly):** these two modules formalize the rational-congruence reduction and the 2-adic diagonal signature (`Σ d ≡ 2`, `∏ d ≡ 1 (mod 8)`, `hasse2 d = -1`) for both corank-0 (15-pivot) and corank-1 (14-pivot) $M_{sS}$ minors. They do **not** yet formalize that `hil2` equals the 2-adic Hilbert symbol, Hasse–Witt congruence invariance, the $p=7$ and remaining places, or Hasse–Minkowski itself.

---

## 3. Clean-Room Engine 2 Production Candidate (`engine2_d1_v4`, EXPLORED)

Source and logs: `scratch/r00_wave5_20261205/track3_e2_v4/` (SHA-256 manifest `12/12 OK`; zero `engine1*` files opened or inspected).

- **Build & static/runtime audits:**
  - `clang++ -O3 -std=c++20 -Wall -Wextra -lgmp`: exit 0, **0 warnings** (`build.log`).
  - Independent `otool -tV` check: **0 floating-point arithmetic instructions** (both Note 82 regex and stricter `fmadd/fcmp/fcsel/fcvt/frint` regex; `otool_zero_fp.log`).
  - `nm -u`: 100 undefined symbols, **0 FP math runtime symbols** (`nm_u.log`).
  - ASan + UBSan (`-O1 -g -fsanitize=address,undefined`): 0 warnings (`build_asan.log`), **0 ASan/UBSan/LSan findings** across full controls (`v4` default and `--msS-exact-sq`) and full `b_2267` runs (`sanitizers_asan_ubsan.log`).
  - `GPROJ[t]` global-overwrite audit: no global projector state is consumed after any child recursion.
- **Controls (`controls_v4.log`):** **80/80 PASS** and **35/35 positive frames PASS** under both `v4` default and `v4 --msS-exact-sq`. Positive-control coverage caveat (Criterion 4): no $m=7$ positive frame has $n \ge 15$, so the `--msS-exact-sq` branch is not exercised by natural positive frames; its soundness rests on the now-promoted Lean proof `ConwayLattice.MsSExactSquare.msS_minor_isSquare` / `sylvester2_mate_M_sS_exact_sq` plus unit arithmetic self-tests.
- **Paired single-threaded benchmarks (`bench_cal24_parity.log`, `nice -n 10`, total wall 4,020.7 s):**

| Block | `e2_v3` nodes (D3/D4/D5) | `e2_v3` wall (s) | `v4` default nodes (D3/D4/D5) | `v4` wall (s) | `v4/v3` wall speedup | `v4 --msS` nodes (D3/D4/D5) | `v4 --msS` wall (s) | `--msS` node cut | Survivors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `b_2267` | 63,961 (55,240/1,871/0) | 13.83 | 7,017 (162/5/0) | 3.40 | 4.07× | 6,944 (92/2/0) | 3.19 | 1.0% | 0/0/0 |
| `b_2752` | 155,393 (108,801/34,611/0) | 28.05 | 12,586 (517/88/0) | 5.82 | 4.82× | 12,189 (149/59/0) | 5.68 | 3.2% | 0/0/0 |
| `b_0544` | 200,553 (132,588/62,785/212) | 40.47 | 24,745 (10,772/9,005/0) | 7.39 | 5.48× | 21,590 (8,319/8,303/0) | 7.27 | 12.8% | 0/0/0 |
| `b_1089` | 45,491 (34,393/2,240/0) | 6.39 | 8,904 (38/8/0) | 2.33 | 2.74× | 8,864 (5/1/0) | 2.29 | 0.4% | 0/0/0 |

- All 4 core `v4` default node counts match `bench_r4` (Note 82) identically, and `--msS-exact-sq` reproduces the Round-4 probe reductions (`b_2267` D4 `5 → 2`, `b_2752` D4 `88 → 59`).
- On the 24-block `cal24` suite at a 100 s/block cap: **9/24 blocks** (`b_0`, `b_272`, `b_544`, `b_680`, `b_1089`, `b_1825`, `b_2119`, `b_2267`, `b_2630`) finished with **0 survivors** under both `v4` default and `v4 --msS-exact-sq` (`--msS-exact-sq` reduced both nodes by 0.4%–12.8% and wall time on all 9/9 completed blocks). The remaining **15/24 blocks** hit the 100 s cap and are **not closed** by this run.

---

## 4. Closed Dead Ends from the `openai/math` Audit (EXPLORED)

1. **Family `266a` — degree-6 coupled $(Q,S)$ moment/SOS relaxation (`scratch/r00_wave5_20261205/track2_266a_sos/`, SHA-256 `35/35 OK`):**
   - Built exact $W(B_m)$-invariant 4-orbit $(Q,S)$ distributions with finite-size contractions, localised spectral PSD blocks, flag blocks, and a 2,584-dim edge-moment block.
   - Gate 0 positive controls (`m=2`, four `m=11` graphs) pass with 0 exact residuals; negative controls (`m=2 K=\emptyset`, `m=3, 4, 5`) are refuted linearly with exact `Fraction` Farkas certificates (`m=6` non-existent passes level 4 with PSD).
   - Target `m=7 kneser0_noC4` at level 4 (`core+graph`) is **feasible** (`witness_m7_core_L4_graph.txt`: exact rational point with 0 residual on all 2,523/3,339/6,968 equations, all entries $\ge 0$, float PSD $\lambda_{\min} \ge -4.9\times 10^{-14}$). $(Q,S)$ coupling tightens no level-3 $Q$ marginal (LP level 4: 0/44; SDP level 3: max diff $6.7\times 10^{-7}$, solver noise). Also corrected a false even-$S$-degree assumption in the brief (`E[S_cx S_cy ; Q_xy=0] = -1/56` on BvLS).
   - **Disposition:** Closed at level 4 (4 orbits); do not pursue higher levels unless a fundamentally new constraint is identified.

2. **Family `173` — symbolic/generic rank and matching relaxations (`scratch/r00_wave5_20261205/track4_173_symrank/`, SHA-256 `6/6 OK`):**
   - Symbolic/generic rank, Edmonds/Tutte matching, König–Hall, and pinned $(S_o)/(U_e)$ look-ahead are uniformly saturated and $K$-blind across 363 controls and `r00` single-line blocks.
   - **Disposition:** Closed.

---

## 5. Next Highest-Leverage Engineering & Formalization Steps

1. **Exact C++ implementation of the corank-1 Hasse–Minkowski (`W15`) rule** (zero-FP exact integer arithmetic: Legendre/Jacobi + 2-adic Hilbert symbols on exact Bareiss/Gram diagonalization, ported cleanly into `engine2_d1_v4` behind a feature flag and benchmarked on `cal24`, especially the 15 blocks that hit the 100 s cap). Note 82 §4.3 showed 55,036/55,240 D3 and 1,871/1,871 D4 rejections on `b_2267` in exploratory Python — potentially an order-of-magnitude deeper cut than `--msS-exact-sq`.
2. **Formalizing the remaining classical Hasse–Minkowski bridge in Lean** (either connecting `MsSHasse2Adic`/`MsSHasseW15Bridge` to Mathlib quadratic forms / Hilbert symbols if feasible, or documenting the exact classical citation boundary cleanly before any Criterion-3 promotion).
3. **Dual-engine parity (Criterion 2):** Only when `omarchy` finishes or when both Engine 1 and Engine 2 carry the certified cut set (never touching `omarchy` while Run 1 is active).
