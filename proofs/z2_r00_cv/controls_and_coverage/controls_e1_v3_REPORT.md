# Criterion 4 External Control & Coverage Harness Report — `engine1_d1_v3.cpp`

- **Target source (UNCHANGED):** `../trackA_e1_v3/engine1_d1_v3.cpp`
- **Target SHA-256 (verified before AND after):** `fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c`
- **Unchanged production binary:** `../trackA_e1_v3/build/engine1_d1_v3` (`8ba0e56957a4426444f9d6835a45785bf65b5a7dc6cd23841b6fa357bea3a04d`)
- **Harness source:** `controls_search_e1_v3.cpp` (includes `../trackA_e1_v3/engine1_d1_v3.cpp` unchanged via `#define main engine1_v3_orig_main`)
- **Toolchain:** Apple clang 17.0.0 (`clang-1700.6.3.2`, arm64-apple-darwin24.6.0) + Homebrew GMP (`-I/opt/homebrew/include -L/opt/homebrew/lib -lgmp`)
- **Compiler flags:** `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math` (`0` warnings on both `controls_search_native` and `controls_search_cov`)
- **Clean-room boundary (Criterion 2):** Zero `engine2*` files, `trackB_crit3/harness/`, `trackB_crit3/controls/`, or Wave 5/6 engine2 directories were read or inspected.
- **Epistemological status (`AGENTS.md` §2):** This harness closes Criterion 4 blockers **C4-1**, **C4-2**, and **C4-3** from `../audit_e1_v3_criteria/REPORT.md` for `engine1_d1_v3.cpp` without modifying `engine1_d1_v3.cpp`. Mathematical status of `r00`, `hZ2`, and Run 1 remains **PENDING** / **EXPLORED** until full 2,848-block execution and independent cross-verification (Criterion 2) complete.

---

## 1. Blocker Closure Summary (`C4-1`, `C4-2`, `C4-3`)

| Blocker | Scope (from `audit_e1_v3_criteria/REPORT.md`) | Harness Mode(s) | Outcome | Status |
|---|---|---|---|---|
| **C4-1** | `v3_exact_row`, `border_minor` (`_i128`/`_mpz`), `adj_i128`, `dotA`, `sylv_pair_ok`, `sylv_filter<7>` untested at actual search call sites | `--mode v3_exact`, `--mode sylv`, `--mode replay` | All functions directly exercised with positive controls, fault-injection negative controls, and independent GMP oracles: **334/334 PASS**, **7,259 oracle checks**, **`ORACLE_FAILS 0`** | **CLOSED** |
| **C4-2** | `corank0_sq_ok(..., false)` had zero negative controls anywhere | `--mode v3_exact`, `--mode sylv` | Direct positive (`32`) and negative (`36`) controls across all 4 projectors (`LAM = 14, 28, 21, 105`, incl. >64-bit GMP), plus `exact=true` (`6` pos, `8` neg), plus live `v3_exact_row<7>` (`k_c0 = 74`, `sQ_c0_acc = 8`, `sS_c0_false_rej = 59`) and `sylv_pair_ok` (`sQ` acc/rej), plus CLI `--corank0-off` ablation | **CLOSED** |
| **C4-3** | Actual search functions (`enumerate_rows`, `l345_extend`, `laws_extend`, `extend_f7_copy_ok`, `check_mod49_343_candidate`, `mod49_343_row`, `cd08_row`, `compute_hier`, `compute_stab_r0`, `reduce_by`) bypassed by standalone duplicates in `--controls` | `--mode replay`, `--mode neg_comb` | All 35 positive frames replayed (`4,769/4,769 PASS`, `40,536` `--self-audit` checks, `0` disagreements); all active combinatorial, hierarchy, symmetry, 7-adic, and CD08 search rules directly tested positive + negative (`200/200 PASS`, **107,887 oracle checks**, **`ORACLE_FAILS 0`**) | **CLOSED** |

---

## 2. Native vs. Instrumented Determinism & Overall Harness Results

Both binaries (`build/controls_search_native` `0e14bdeb...` and `build/controls_search_cov` `65f8f108...`) were compiled with `0` warnings and executed across all 4 control modes. Stdout SHA-256 digests match **byte-for-byte** (`diff -u logs/cases_native.sha256 logs/cases_instrumented.sha256` empty):

| Mode | Assertions PASS | FAIL | Oracle Checks | `ORACLE_FAILS` | Stdout SHA-256 (Native == Instrumented) |
|---|---:|---:|---:|---:|---|
| `replay` | 4,769 | 0 | 0 *(40,536 `--self-audit`)* | 0 | `915f3ef69e65cea7a5b54056a08cbe2beb730fa5ca0ba45b44bab261351f0688` |
| `neg_comb` | 200 | 0 | 107,887 | 0 | `0241afc40c5b8a50985055d0d47b1b84732ecdb089100652e856080e43865fe1` |
| `v3_exact` | 214 | 0 | 6,926 | 0 | `cc47ffd72e6c58f9cfd348f89f8f1d70c3d9d62ba5510cdb51657aebe960fea4` |
| `sylv` | 120 | 0 | 333 | 0 | `3efd3dd39a8aad9037446aff01a92fe26b8cb842e99ea7a208dad7eece17be4d` |
| **TOTAL** | **5,303** | **0** | **115,146** | **0** | **4/4 identical** |

---

## 3. Detailed Per-Rule Positive, Negative & Oracle Hit Counts

### 3.1 Positive Frame Replay & Symmetry (`--mode replay`)
- **35/35 positive frames replayed** (`896` orbit-extension steps, `40,536` live `g_self_audit = 1` interval-vs-Bareiss cross-checks, `0` disagreements):
  - **`M = 7` frames** (`k3_root0` `n=14`, `r0_star_trackI` `n=12`, `r0_star_trackII` `n=12`): all 7 actual search functions (`enumerate_rows<7>`, `l345_extend<7>`, `laws_extend<7>`, `extend_f7_copy_ok`, `mod49_343_row<7>`, `cd08_row<7>`, `v3_exact_row<7>`) passed at **35/35 steps** (`enum_hits = 35`). At `k3_root0` step `12` (`x=20`, mate `y=21`), `sylv_filter<7>` kept the true `x=20` row (`1 -> 1`).
  - **`M = 2` frames** (`paley9_full`, `paley9_prefix1`): `l345_extend<2>`, `laws_extend<2>`, `cd08_row<2>`, `v3_exact_row<2>` passed; `enumerate_rows<2>` intentionally excluded `Q[0][1]=2` because `engine1_d1_v3` hardcodes `KEmptyQ` (`(x/2)==(w/2) => ub=1`), verified (`mate2_kempty_verified = 1`).
  - **`M = 11` frames** (`bvls_prefix20` ×10, `bvls_ext21` ×10, `bvls_full` ×10 up to `kFN = 48`, plus 47-step mate-free even-orbit slice `{0,2,...,94}` of `bvls_full_0_a0`): `l345_extend<11>`, `laws_extend<11>` (non-closing steps), `cd08_row<11>`, `v3_exact_row<11>`, and full `n=110` `frame_v3_ok<11>` (`4/4` projectors each) all passed.
  - **Forensic scope note on `M = 11`:** `Gen<M>` (`capx[8]`, `esx[8]`, `ssx[8]`, `last_on[8]`) and `laws_extend<M>` (`bases[8]` in `bu3`) hardcode size-8 line arrays in `engine1_d1_v3.cpp` (production search only instantiates `M = 7 <= 8`; `bu3` is an `M = 7` theorem `Z2BlockUnion3`). Accordingly, the harness does not instantiate `enumerate_rows<11>` or `laws_extend<11>` on completed lines.
- **`compute_hier`, `compute_stab_r0`, `reduce_by` (7 roots across all 4 `(tier, no_c4)` combinations):**
  - `k3_root0` (`tier=0, no_c4=0`, `|stab|=4, |M0|=4`, `raw=954 -> red=482`, ground-truth row 20 preserved modulo `M0`, `2->1` dedup verified)
  - `r0_star_trackI` (`tier=0, no_c4=0`, `|stab|=4, |M0|=2`, `2->1` dedup verified)
  - `r0_star_trackII` (`tier=0, no_c4=0`, `|stab|=4, |M0|=2`, `2->1` dedup verified)
  - `b_0544` (`star`, `tier=0, no_c4=0`, `|stab|=16, |M0|=4`, `raw=824 -> red=412`, `2->1` dedup verified)
  - `b_1089` (`single_arc`, `tier=1, no_c4=0`, `|stab|=24, |M0|=4`, `raw=721 -> red=362`, `2->1` dedup verified)
  - `b_2267` (`kneser0`, `tier=2, no_c4=1`, `|stab|=12, |M0|=2`, `2->1` dedup verified)
  - `b_2629` (`kneser0`, `tier=2, no_c4=0`, `|stab|=4, |M0|=2`, `2->1` dedup verified)
  - Every `g ∈ compute_stab_r0(root)` was verified to preserve line-0 `(Q, S)` AND all 42-orbit `Geo<7>::MQ` and `Geo<7>::GM`.

### 3.2 Combinatorial, 7-adic & CD08 Search-Function Controls (`--mode neg_comb`)
- **`enumerate_rows<7>` & `Gen<7>::rec`:**
  - Inline F7 RREF (`st.f7.rank >= 12`): `15` rank-12 states + `104` rank-13 states on `b_0544`: `46,666` rows kept, `64,852` rows pruned; differential oracle against `extend_f7_copy_ok` on all `111,518` unpruned rows -> **`ORACLE_FAILS 0`**.
  - Domain & pruning controls: `KEmptyQ` (`ub=1` on mate), `hier.tier>=1` (`MQ==1 => ub<=1` on `b_2267` `x=12`), `hier.tier>=2` (`x^1 => ub=0` on `b_2267` `x=13`), `closes` forced line completion (`k3_root0` `x=11` + `b_0544` `x=12` vs `g_gen_skip=16`), `Bx/Ax`, `asg` pairwise, `L3`, and line caps (`g_gen_skip` bits `2, 4, 8, 32`).
- **`l345_extend<7>`:** Positive controls (`k3_root0`, flipped `L3(w)`, clean `L5(x,w)`, clean `L5(w,w2)`) and fault-injected negative controls directly triggering **every** exit branch: `L3(x)` (line 4165), `L4(x)` (line 4168), `L3(w)` (line 4181), `L4(w)` (line 4183), `L5(x,w)` (line 4207), `L5(w,w2)` (line 4220) -> **100.00% line coverage, 98.91% region coverage**.
- **`laws_extend<7>`:** Direct positive AND fault-injected negative controls for all 10 active checks: `hier.tier>=1`, `hier.tier>=2`, `hier.no_c4`, `arc_partner`, `a1_star_cross`, `a3`, `arc`, `b1` (`off==2`), `odd` cycle, and `bu3`.
- **`check_mod49_343_candidate` & `mod49_343_row<7>`:**
  - Direct `check_mod49_343_candidate` controls:
    - `r == 13`: `5` accepts, `1` `Leg49` reject, `1` `Rank2_49` reject, `5` `Val7_Odd` rejects (diag `49/98/245` + deg-2×2), plus `d343 % 7 != 0` & `r343 % 7 != 0` early-return passes.
    - `r == 12`: `3` accepts, `1` `Leg49` reject, `1` `Rank2_49` reject, `1` `Val7_Odd` **must-pass** (`val7_rk12_v7_2_must_pass` returns `0`), plus `d49 % 7 != 0` & `r49 % 7 != 0` early-return passes.
  - Differential oracle on `mod49_343_row<7>` over real search states (`b_0544`, `b_1089`, `b_2267`): `20,365` calls (`16,404` pass, `3,032` Leg49/Rank2 reject, `929` Val7_Odd reject) vs independent `raw_mod49_343` -> **`ORACLE_FAILS 0`**.
- **`cd08_row<7>` (with `g_self_audit = 1`):** `2,568` accepts, `9,599` rejects (`6,492` `iv_schur`, `4` `iv_rank`, `11,476` `iv_fast`) vs independent GMP Bareiss on all 4 projectors -> **`ORACLE_FAILS 0`**.

### 3.3 `border_minor`, `corank0_sq_ok`, and `v3_exact_row<7>` (`--mode v3_exact`)
- **`border_minor_i128` vs `border_minor_mpz`:** `40` real PSD blocks across all 4 projectors (`ORACLE_FAILS 0`), forced `xp.big = true` fallback (`40/40`), plus organic `__int128` overflow in `xpiv_build` (`10×10`, `diag = 10^5`, `D_10 ≈ 10^50 > 2^125`) exercising GMP redo (`g_xpiv_mpz += 1`) and `border_minor_mpz` fallback (`g_mpz_border += 1`) matching independent GMP Bareiss (`ORACLE_FAILS 0`).
- **`corank0_sq_ok` (C4-2 closure):**
  - `exact = false`: `32` positives (`8` per projector `LAM ∈ {14, 28, 21, 105}`, incl. >64-bit GMP) and `36` negatives (`9` per projector with non-square prime-to-`LAM` cofactors, incl. >64-bit GMP).
  - `exact = true` (`MsSExactSquare`, `LAM = 28`): `6` positives and `8` negatives (including `2, 7, 14, 28`, which pass `exact=false` and reject under `exact=true`).
- **`v3_exact_row<7>` + independent GMP Bareiss / `w15_matrix_verdict_mpz` oracle:**
  - `6,744` live search calls across `b_0544`, `b_1089`, `b_2267`, `b_0000`: `5,012` accepts (`sQ_c0_acc = 8`, `sS_rk14_acc = 461`, `sS_rk15_acc = 14`), `1,732` rejects (`k_c0 = 74`, `k_msS = 59`, `k_w15_det = 59`, `k_p2 = 765`, `k_p7 = 438`, `k_odd = 455`, plus `sS_c0_false_rej = 59` under `g_msS_exact = 0`), **`ORACLE_FAILS 0`**.
  - Curated Gate 0 + synthetic `border_minor` + `w15_parent` + `w15_child` matrix check covering all 9 rank-14/15 classes: `r14(acc=5, p2=5, p7=5, odd=5)`, `r15(acc=5, det=5, p2=5, p7=1 [diag(3,3,1^{13})], odd=5)`, **`ORACLE_FAILS 0`**.

### 3.4 `adj_i128`, `dotA`, `sylv_pair_ok`, and `sylv_filter<7>` (`--mode sylv`)
- **`adj_i128` & `dotA`:** `39` PD parent blocks across ranks `1..15` (`sQ` and `sS`): verified `adj == adj^T`, `Mp * adj == det * I` in exact GMP, `det == xp.D[r]`, and `dotA` exact equality with naive GMP `cu^T adj cv` -> **`ORACLE_FAILS 0`**.
- **`sylv_pair_ok` + independent `(r+2)×(r+2)` bordered GMP oracle:** Direct positive & negative hits across every branch: `Dx < 0`, `r < 13` (`N < 0`, `N == 0`, `N > 0`), `r == 14` (`N > 0` rank-cap reject, `N == 0` accept), `r == 13` `sQ` (`Corank0_Sq` accept & reject), and `r == 13` `sS` (`acc=5`, `MsSExactSquare=5`, `W15 det=5`, `p=2: 5`, `p=7: 1`, `odd p: 5`) -> **`ORACLE_FAILS 0`**.
- **`sylv_filter<7>` + independent pairwise bordered GMP oracle:**
  - `72` real D2→D3 / mate-pair states across `b_0544`, `b_2267`, `b_0000`, `b_1089` under BOTH default `kSylvDefault = 2048 | (1<<19)` (`11` kept, `464` killed) AND strict `2048` (`11` kept, `464` killed) -> exact bitmask match (`ORACLE_FAILS 0`).
  - Synthetic fault-injected children on `b_0544` verifying rejection by `w_ok` (line cap), `ww_ok` (`(U)/(S)`), and `sum_qx` cap.

---

## 4. CLI Black-Box Ablation & `--self-audit` (Unchanged Production Binary)

Executed `../trackA_e1_v3/build/engine1_d1_v3` across all 3 strata (`b_0544` `star`, `b_1089` `single_arc`, `b_2267` `kneser0`). Baseline flags: `--mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2`. Every run terminated with `EXIT 0`, `SELFTEST ok`, `survivors = 0`, `unfactored = 0`, `uncertified_float_rejects 0`.

| Block (Stratum) | Variant | Nodes | MaxD | `D0, D1, D2, D3, D4, D5` | Time (s) | Key Invariant Verified |
|---|---|---:|---:|---|---:|---|
| `b_0544` (`star`) | Baseline | 20,894 | 4 | `1, 64, 4903, 7902, 8024, 0` | 25.48 | Reference (`hash 1732003795856227553`) |
| `b_0544` (`star`) | `--self-audit` | 20,894 | 4 | `1, 64, 4903, 7902, 8024, 0` | 26.42 | `SELF_AUDIT 1`, bit-for-bit identical `R`-line |
| `b_0544` (`star`) | `--corank0-off` | 20,894 | 4 | `1, 64, 4903, 7902, 8024, 0` | 25.44 | `survivors = 0`, `unfactored = 0` |
| `b_0544` (`star`) | `--sylv-mask 2048` | 20,830 | 4 | `1, 64, 4903, 7838, 8024, 0` | 25.61 | Exact `D0,D1,D2,D4` match (`64` dead D3 pruned earlier) |
| `b_0544` (`star`) | `--mate-sylv-off` | 83,422 | 5 | `1, 64, 4903, 70420, 8024, 10` | 39.55 | Exact `D0,D1,D2,D4` match, `survivors = 0` |
| `b_1089` (`single_arc`) | Baseline | 8,858 | 2 | `1, 188, 8669, 0, 0, 0` | 9.19 | Reference (`hash 12204031432245674987`) |
| `b_1089` (`single_arc`) | `--self-audit` | 8,858 | 2 | `1, 188, 8669, 0, 0, 0` | 9.43 | `SELF_AUDIT 1`, bit-for-bit identical `R`-line |
| `b_1089` (`single_arc`) | `--corank0-off` | 8,862 | 4 | `1, 188, 8669, 2, 2, 0` | 9.11 | Confirms `Corank0_Sq` active; `survivors = 0` without it |
| `b_1089` (`single_arc`) | `--sylv-mask 2048` | 8,858 | 2 | `1, 188, 8669, 0, 0, 0` | 9.26 | Exact `D0,D1,D2,D4` match |
| `b_1089` (`single_arc`) | `--mate-sylv-off` | 9,441 | 3 | `1, 188, 8669, 583, 0, 0` | 9.04 | Exact `D0,D1,D2` match, `survivors = 0` |
| `b_2267` (`kneser0`) | Baseline | 6,856 | 4 | `1, 278, 6571, 4, 2, 0` | 6.48 | Reference (`hash 15087082989328818774`) |
| `b_2267` (`kneser0`) | `--self-audit` | 6,856 | 4 | `1, 278, 6571, 4, 2, 0` | 6.74 | `SELF_AUDIT 1`, bit-for-bit identical `R`-line |
| `b_2267` (`kneser0`) | `--corank0-off` | 6,899 | 4 | `1, 278, 6571, 26, 23, 0` | 6.45 | Confirms `Corank0_Sq` active; `survivors = 0` without it |
| `b_2267` (`kneser0`) | `--sylv-mask 2048` | 6,856 | 4 | `1, 278, 6571, 4, 2, 0` | 6.48 | Exact `D0,D1,D2,D4` match |
| `b_2267` (`kneser0`) | `--mate-sylv-off` | 8,035 | 4 | `1, 278, 6571, 1183, 2, 0` | 6.29 | Exact `D0,D1,D2` match, `survivors = 0` |

---

## 5. LLVM Source-Based Coverage Summary (`engine1_d1_v3.cpp`)

Full reports archived in `coverage/report_controls.txt` (controls only) and `coverage/report_with_dfs.txt` (controls + `dfs_smoke` on `b_1089`, `b_2267`).

- **Whole file (`engine1_d1_v3.cpp`, 5,618 lines):**
  - Controls only: **69.22% lines**, **65.17% regions**, **71.36% functions** (142/199)
  - Controls + `dfs_smoke`: **83.54% lines**, **77.35% regions**, **86.43% functions** (172/199)

| Function (previously 0% in `--controls` where noted) | Controls Reg% | Controls Line% | Controls Br% | +DFS Reg% | +DFS Line% | +DFS Br% |
|---|---:|---:|---:|---:|---:|---:|
| `enumerate_rows<7>` *(was 0%)* | 91.89% | 96.63% | 83.73% | 91.89% | 96.63% | 83.73% |
| `Gen<7>::rec` *(was 0%)* | 99.15% | 100.00% | 94.90% | 99.15% | 100.00% | 94.90% |
| `l345_extend<7>` *(was 0%)* | 98.91% | 100.00% | 98.57% | 98.91% | 100.00% | 98.57% |
| `laws_extend<7>` *(was 0%)* | 97.16% | 96.84% | 91.12% | 97.16% | 96.84% | 91.12% |
| `St<7>::extend_f7_copy_ok` *(was 0%)* | 100.00% | 100.00% | 100.00% | 100.00% | 100.00% | 100.00% |
| `f7_extend` | 97.59% | 100.00% | 96.55% | 97.59% | 100.00% | 96.55% |
| `build_mod49_state` | 96.26% | 100.00% | 94.59% | 96.26% | 100.00% | 94.59% |
| `check_mod49_343_candidate` *(was 0%)* | 99.15% | 100.00% | 94.19% | 99.15% | 100.00% | 94.19% |
| `mod49_343_row<7>` *(was 0%)* | 95.45% | 100.00% | 92.86% | 95.45% | 100.00% | 92.86% |
| `cd08_row<7>` *(was 0%)* | 90.62% | 100.00% | 78.57% | 90.62% | 100.00% | 82.14% |
| `v3_exact_row<7>` *(was 0%)* | 95.00% | 100.00% | 92.86% | 95.00% | 100.00% | 92.86% |
| `xpiv_build` | 87.16% | 89.91% | 83.70% | 87.16% | 89.91% | 83.70% |
| `border_minor` *(was 0%)* | 100.00% | 100.00% | 75.00% | 100.00% | 100.00% | 75.00% |
| `border_minor_i128` *(was 0%)* | 88.89% | 100.00% | 80.00% | 88.89% | 100.00% | 80.00% |
| `border_minor_mpz` *(was 0%)* | 92.59% | 100.00% | 85.71% | 92.59% | 100.00% | 85.71% |
| `corank0_sq_ok` *(was 0% neg)* | 91.67% | 100.00% | 85.71% | 91.67% | 100.00% | 85.71% |
| `w15_parent` | 95.45% | 100.00% | 90.91% | 95.45% | 100.00% | 90.91% |
| `w15_child` | 97.37% | 100.00% | 90.00% | 97.37% | 100.00% | 90.00% |
| `adj_i128` *(was 0%)* | 93.18% | 100.00% | 89.29% | 93.18% | 100.00% | 89.29% |
| `dotA` *(was 0%)* | 88.24% | 100.00% | 66.67% | 88.24% | 100.00% | 66.67% |
| `sylv_pair_ok` *(was 0%)* | 86.67% | 90.00% | 68.57% | 86.67% | 90.00% | 68.57% |
| `sylv_filter<7>` *(was 0%)* | 80.29% | 96.55% | 69.69% | 80.53% | 96.55% | 70.00% |
| `compute_hier` *(was 0%)* | 96.30% | 100.00% | 95.24% | 96.30% | 100.00% | 95.24% |
| `compute_stab_r0` *(was 0%)* | 100.00% | 100.00% | 100.00% | 100.00% | 100.00% | 100.00% |
| `reduce_by` *(was 0%)* | 94.12% | 100.00% | 87.50% | 100.00% | 100.00% | 93.75% |
| `dyn_tri_after` *(was 0%)* | 94.12% | 100.00% | 91.67% | 94.12% | 100.00% | 91.67% |
| `search_root<7>` | 0.00% | 0.00% | 0.00% | 82.24% | 80.11% | 63.38% |

### Honest Accounting of Unexecuted Regions
Direct inspection via `xcrun llvm-cov show` confirms that the remaining uncovered lines in the active search functions are strictly:
1. **Hard-abort (`die(...)`) overflow / invariant-violation guards** (e.g., `adj_i128` overflow, `sylv_pair_ok` `qxy`/`beta` overflow, `corank0_sq_ok` `det <= 0`, `v3_exact_row` negative minor after CD08 accept) — unreachable on valid `M = 7` inputs per Criterion 1 bounds.
2. **Debug-only print blocks** (`if (g_dbg)` at lines 4385–4390 and 4731–4734).
3. **Disabled / non-Run-1 code paths** (`--controls` standalone `*_viol` duplicates, `--gate0` harness, `r0r1`/`k3` legacy orders, `g_sylv_mask & 1` raw-carried experiment bit, `xpiv_build` non-PSD rejection inside `v3_exact_row` which runs post-CD08).
4. **Deep line-completion branches in `sylv_filter<7>`** (`close_ex0`/`close_ex1` lines 4621, 4627), which only activate when a mate pair `(x, y)` completes a line (`d >= 10`, never reached on blocks refuted at `d <= 5`).

---

## 6. Reproducibility & Integrity Manifest

- Re-run end-to-end: `./run_all.sh` (from this directory).
- Complete SHA-256 inventory: `sha256_manifest.txt` (verified with `shasum -a 256 -c sha256_manifest.txt`).
- Final verification: `../trackA_e1_v3/engine1_d1_v3.cpp` SHA-256 = `fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c` (unchanged).
