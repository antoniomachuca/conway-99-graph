# Note 85 — `r00` ($K = \emptyset$): Dossier Against the `COMPUTATIONALLY VERIFIED` Criteria

> [!WARNING]
> **Status on 2026-12-10: all five criteria have evidence on disk, and `r00` ($K = \emptyset$) is COMPUTATIONALLY VERIFIED, not PROVED. The `proofs/z2_r00_cv/` bundle was built on 2026-12-10 by the coordinator (§6.2). Criterion 2 rests on a judgement the user accepted on 2026-12-10: 542 blocks differ at depth 3 only (§1.3). Through the PROVED Lean hook implications (§7), `hZ2` (`NoInvolutionOneFixed`) and $\mathrm{Aut}(G) = \{1\}$ are COMPUTATIONALLY VERIFIED, not PROVED. `3K_2` stays PENDING. The existence of the 99-graph stays open. Run 1 Part B finished (2,386/2,386, 0 survivors) and the 2,848/2,848 cross-pool verifier passed. Stage 3 (nanoda plus Lean-kernel replay in landrun) passed on all 11 modules (§7). Promoted to `docs/` on 2026-12-10, without the `/egm` + `unslop` review, which is still pending.**

- **Draft date:** 2026-12-07 · **Closure audit date:** 2026-12-09 (Run 1 Part B final log line, cross-pool verifier report `logs/full_2848_closure_audit_20261209T123050Z.txt`)
- **Branch:** `feat/aut-trivial-reduction` · **Base commit:** `4b22ff8a8e7f8a3213335dfff09d82825c4e8e38`. No archive or promotion commit exists. Nothing from this closure was committed. Three Lean files used below are untracked in git: `Conway/Z2R00Hook.lean`, `ConwayLattice/ConwayLattice/R00GrandHook.lean` and `ConwayLattice/ConwayLattice/HilbertReciprocityW15Corank2.lean`.
- **What was recomputed in the 2026-12-09 closure pass:** all run totals, strata, cross-pool counts, snapshot verifications, binary SHA-256 digests, the x86-64 FP disassembly audits, the four local pre-closure manifests, and the Stage 3 results (completed 2026-12-10 01:57 UTC). Every other figure (Criterion 3 and 4 harness counts, coverage percentages, catalog regeneration counts, the Mac ARM64 audits) is carried over from the cited reports and was not re-run in this pass.
- **Primary compute host (`omarchy`):** `~/conway_kit/r00_phase7_20261130` (`Linux omarchy 7.2.5-3-omarchy x86_64`, Intel i9-9900KF 16 threads, `g++ (GCC) 16.2.1 20260810`, GMP `6.3.0`)
- **Local audit host (macOS):** Apple M2 (`arm64-apple-darwin24.6.0`, Apple clang `17.0.0` / `clang-1700.6.3.2`, Homebrew GMP)
- **Clean-room boundary (Criterion 2):** This draft was compiled without reading or inspecting any `engine2*` C++ source files. All Engine 2 figures are drawn strictly from audited `REPORT.md` files (`trackB_crit3/REPORT.md`, `trackC_crit3/REPORT.md`), Notes 83–84, and `scratch/HANDOFF_20261207_1300.md`.
- **Forensic provenance rule (`AGENTS.md` §3):** The omarchy logs cited below were re-read on 2026-12-09. Byte copies are staged locally under `scratch/r00_wave7_20261205/closure_stage_20261209/omarchy_stage/`, which mirrors the omarchy relpaths under `~/conway_kit/r00_phase7_20261130/`.

---

## 1. Executive Summary and Strict Five-State Status Table (`AGENTS.md` §2)

### 1.1 Scope and Logical Chain

- **Target claim (`r00`, $K = \emptyset$):** No `Matrix99.Z2Quotient.QuotientSystem Q S` at $m = 7$ satisfies `KEmptyQ Q` (equivalently, no flip84-invariant Conway residual $X$ has `KE X`, i.e. zero kind-2 bases).
- **Connection to `hZ2` and $\mathrm{Aut}(G) = \{1\}$:**
  1. `Matrix99.Z2Quotient.quotient_forward` (`Conway/Z2Quotient.lean`, **PROVED (choice-free)**, `[propext, Quot.sound]`) maps any `FlipConway X` with `KE X` to a `QuotientSystem Q S` with `KEmptyQ Q`.
  2. `Matrix99.Z2KNonEmptyHook.noInvolution_of_noKEdge_noKE` (`Conway/Z2KNonEmptyHook.lean`, **PROVED (choice-free)**, `[propext, Quot.sound]`) derives `NoInvolutionOneFixed` (`hZ2`) from `NoKEdge` ($K \ne \emptyset$, Note 77, **COMPUTATIONALLY VERIFIED**) together with `¬ ∃ X, FlipConway X ∧ KE X` (`r00`).
  3. `Matrix99.conway_aut_trivial_of_hZ2` (`ConwayLattice/ConwayLattice/GrandClassificationOrder11.lean`, **PROVED (classical)**, `[propext, Classical.choice, Quot.sound]`) derives $\mathrm{Aut}(G) = \{1\}$ for every Conway adjacency matrix `ConwayAdj A` from `hZ2` alone (orders 3, 5, 7, 11 and all prime-order reductions are already formally **PROVED** in Lean without external computational hypotheses).
- **Strict epistemological distinction (`AGENTS.md` §2):** Even once all five criteria below are closed, `r00`, `NoKEdge`, `hZ2`, and $\mathrm{Aut}(G) = \{1\}$ hold at the **COMPUTATIONALLY VERIFIED** standard, **not** formal **PROVED** (Lean/DRAT). **The existence of Conway's 99-graph (`srg(99, 14, 1, 2)`) remains OPEN / PENDING:** a rigid Conway 99-graph ($\mathrm{Aut}(G) = \{1\}$) is completely unaffected by excluding nontrivial automorphisms.

### 1.2 Five-State Taxonomy Table

| Component / Claim | Current Operational State | Target Post-Closure State | Exact Evidence / Location |
|---|---|---|---|
| Automorphism reduction `conway_aut_trivial_of_hZ2` (given `hZ2`) | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) | Unchanged | `ConwayLattice/ConwayLattice/GrandClassificationOrder11.lean` |
| Order-11 kernel exclusion `no_rowZeroSorted`, `conway_literature_bounds_kernel` | **PROVED (choice-free)** (`[propext, Quot.sound]`) | Unchanged | `ConwayLattice/ConwayLattice/GrandClassificationOrder11.lean`, `Conway/Z11Kernel/E0.lean` |
| Hook `noInvolution_of_noKEdge_noKE` (`NoKEdge ∧ ¬r00 → hZ2`) | **PROVED (choice-free)** (`[propext, Quot.sound]`) | Unchanged | `Conway/Z2KNonEmptyHook.lean` |
| Universal $K \ne \emptyset$ (`NoKEdge`, `r01–r28`, 259,111 blocks) | **COMPUTATIONALLY VERIFIED** (2026-11-22) | Unchanged | Note 77 (`docs/hz2_paths/77_kne_universal_cv_dossier.md`), `proofs/z2_kne_catB_audit/` |
| `r00` combinatorial / hierarchy / symmetry rules (`Z2D1Reduction`, `Z2R00CombCuts`, `R00CVQuotient`, `R00CVReduce`) | **PROVED (choice-free)** (all ⊆ `[propext, Quot.sound]`) | Unchanged | Notes 80, §4.1 (`4b22ff8`, `final_lean_audit.log`) |
| `r00` 7-adic, `Corank0_Sq`, `MsSExactSquare`, `W15` Hasse corank 0/1, `R00CV{Arith,Cert,QuadIndex,SchurBridge}` | **PROVED (classical)** (plus 3 choice-free in `R00CVArith`, 4 choice-free in Wave 6, 14 choice-free in M1–M9) | Unchanged | Notes 81–84, §4.1 (`4b22ff8`, `final_lean_audit.log`) |
| `r00` Run 2 (`engine2_d1_v5b_gcc`, `2,848/2,848` blocks, `0` survivors) | **EXPLORED** (one engine's run; Criterion 2 component) | Unchanged | `omarchy:runs/run2_e2v5b_d1/` (§3.2) |
| `r00` Run 1 Part A (`engine1_d1_v2_gcc`, `462` blocks, `0` survivors) | **EXPLORED** (Criterion 2 component; the `462` summary logs match `SNAPSHOT_20261205.sha256`, but `blocks/` still receives files, §3.3) | Unchanged | `omarchy:runs/run1_e1_d1/` (§3.3) |
| `r00` Run 1 Part B (`engine1_d1_v3_gcc`, `2,386` remaining blocks) | **EXPLORED** (finished `2,386/2,386`, `failures=0`, `0` survivors; Criterion 2 component) | Unchanged | `omarchy:runs/run1_e1v3_d1/` (§3.5) |
| Nonexistence of `r00` ($K = \emptyset$) | **COMPUTATIONALLY VERIFIED** (2026-12-10; all five criteria, §1.3) | Formal PROVED needs a kernel-checked search or DRAT certificates (§9) | This dossier, `proofs/z2_r00_cv/` |
| `hZ2` (`NoInvolutionOneFixed`) and $\mathrm{Aut}(G) = \{1\}$ | **COMPUTATIONALLY VERIFIED** (2026-12-10; `NoKEdge` CV + `r00` CV + PROVED Lean implications) | Never PROVED by this route; formal PROVED needs `NoKEdge` and `r00` certified in Lean/DRAT | Lean hook implications (§7): `Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min`, `R00GrandHook.conway_aut_trivial_of_noKEdge_noR00Line0Min`; older route via | Via `noInvolution_of_noKEdge_noKE` + `conway_aut_trivial_of_hZ2` |
| $3K_2$ partner 3-cycle exclusion | **PENDING** | **PENDING** (not resolved by `r00` computation directly, except vacuously if `r00` is empty) | Note 82 §6 |
| Existence of Conway's 99-graph (`srg(99, 14, 1, 2)`) | **PENDING (OPEN)** | **PENDING (OPEN)** | Rigid graphs ($\mathrm{Aut}(G) = \{1\}$) remain completely open |

### 1.3 Five-Criterion Checklist Summary (`AGENTS.md` §2)

| # | Criterion (`AGENTS.md` §2) | Current Status | Summary of Verified Evidence / Remaining Gate |
|---|---|---|---|
| **1** | Rigorous arithmetic (zero uncertified FP heuristics) | **MET** (evidence on disk) | §2. Re-run 2026-12-09 on omarchy x86-64: `engine1_d1_v3_gcc` `EXACT_PATH_FP_FREE YES` (rc 0); `engine2_d1_v5b_gcc` has `0` FP-arithmetic, conversion, compare, FMA or MXCSR instructions (only `53` `shufps` lane moves); `engine1_d1_v2_gcc` has FP only in interval and self-test functions and `0` FMA; `2,386/2,386` Part B and `462/462` Part A logs show `SELFTEST ok` and `uncertified_float_rejects 0`. Residual gap: no archived build log of `engine1_d1_v2_gcc` flags (§2.1). |
| **2** | Two completely independent implementations matching exhaustively | **MET** (evidence on disk, under the documented comparison rule; the user accepted the depth-3 differences on 2026-12-10: the per-block verdict and depths 4–7 agree exactly, and the 542 depth-3 excesses are leaves with no children) | §3. `2,848/2,848` blocks covered by both engines, `0` survivors in each. Part A: exact `D0..D2` on `462/462`. Part B: exact `D0..D2`, `D4..D7` on `2,386/2,386`; `1,844` blocks bit-identical; `542` with conservative `D3` (+`34,816` total, max `+9,571`). `FULL_2848_AUDIT_STATUS PASS`. The independence claim rests on the clean-room protocol, with the caveat in §3.1 about three black-box alignments. |
| **3** | Audited mathematical reduction + independent catalog regeneration | **MET** (evidence on disk; carried over from Track C, plus Stage 3) | §4 (counts carried over, not re-run) and §7: Stage 3 on 2026-12-09 rebuilt all reduction modules in a sandbox and had nanoda and the Lean kernel accept every `#print axioms` declaration of the six `R00CV*`, the two `r00` hooks, `HilbertReciprocityW15Corank2` and `GrandClassificationOrder11`, under exact allowlists. The bridge from C++ to the Lean definitions is by written proof and differential testing, not extraction (§4.3). |
| **4** | Positive & negative controls covering all active rules | **MET** (per audited reports; not re-run 2026-12-09) | §5. Re-read on omarchy on 2026-12-09: `CONTROLS_PASS 80 80`, `POSITIVE_FRAMES_V3_PASS 35 35`, Gate 0 `55,737` with `UNFACTORED 0`, `CAL24_PARITY_STATUS PASS`. The Engine 2 harness figures come only from `trackB_crit3/REPORT.md` (clean-room). |
| **5** | Complete on-disk reproducibility & SHA-256 manifests | **MET** (2026-12-10) | §6.2. `proofs/z2_r00_cv/`: builder `BUNDLE_STATUS PASS` (`36/36` local, `34` pinned, `15/15` remote, `0` errors). The FP closure audit, Stage 3, the comparator controls and the three untracked Lean files were added afterwards. The master `SHA256SUMS.txt` verifies with `shasum -a 256 -c`, rc 0. |

---

## 2. Criterion 1 — Rigorous Arithmetic

### 2.1 Compiler Flags, Toolchains, and Runtime Environment

Both production engines are compiled without fast-math or fused multiply-add contraction:

| Engine / Binary | Platform & Toolchain | Exact Compiler Flags | Build Result & SHA-256 |
|---|---|---|---|
| `engine1_d1_v3` (local Mac audit) | `arm64-apple-darwin24.6.0`, Apple clang `17.0.0`, Homebrew GMP | `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp` | `0` warnings; binary `8ba0e56957a4426444f9d6835a45785bf65b5a7dc6cd23841b6fa357bea3a04d` (verified on disk) |
| `engine1_d1_v3_gcc` (`omarchy` Run 1 Part B) | `Linux omarchy 7.2.5-3-omarchy x86_64`, `g++ 16.2.1 20260810`, GMP `6.3.0` | `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp` | `BUILD_RC 0` (`logs/build_engine1_d1_v3_gcc_20261206T224128Z.log`); binary `766e8f82c2d7361f4f2a7b347dfc8da538789958a1c8b0e9257cc617a7aa9972` (recomputed with `sha256sum` on 2026-12-09) |
| `engine1_d1_v2_gcc` (`omarchy` Run 1 Part A) | `omarchy` x86-64, `g++`, GMP | `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp` | Source SHA-256 `a610ef5ca3b2003ff33c2b2a8e645225b4c6f9e2eeb21ac333c8dc781c5b3f1f` (local copy and `omarchy:code/engine1_d1_v2.cpp` match); binary `a98d279cd0760c9e4926dd43fcd6233ffb1d9c6faf0c47596d6ba84a61967b8c` (recomputed 2026-12-09; `.comment` reads `GCC: (GNU) 16.2.1 20260810`). **Gap:** omarchy has no archived build log for this binary, so the flags in column 3 have no build-log evidence for the Part A binary. The disassembly has `0` FMA instructions (§2.2 item 4). |
| `engine2_d1_v5b_gcc` (`omarchy` Run 2) | `omarchy` x86-64, `g++`, GMP | `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -lgmp` | Source SHA-256 `82d289145b705a4b08ba2e8138ec6512369ec53fe8e340f1f6ccc06ecc061f49` (per `trackB_crit3/REPORT.md`; not recomputed, clean-room); binary `0b81d3ba48faf41ebbadc194b8565b303579d6c0f912e3549ff797fdaf86bf4d` (recomputed 2026-12-09). The flags in column 3 come from the draft's sources; this pass did not read `build/engine2_d1_v5b_gcc.build.log`, because of the clean-room rule. |

- **Explicit CLI flags (no silent defaults):** In `engine1_d1_v3.cpp` (`audit_e1_v3_criteria/REPORT.md` §1.1), compiled defaults are `--mode II --order k3` with `g_msS_exact = 0`, `g_hasse = 0`. Every Run 1 Part B invocation explicitly passes `--mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2`. Every Run 2 invocation passes `--msS-exact-sq --hasse-w15-full --no-w15-corank2` (with `corank0-sq`, `mate_sylv_mode=2`, `sylv_all_strata`, `carry-mate`, `lazy-rsrq`, `r11-rref` on, `inline-zker` off, corank-2 `W15` off).

### 2.2 Disassembly Floating-Point Audits (ARM64 Clang and x86-64 GCC 16)

1. **`engine1_d1_v3` on macOS ARM64 (`scratch/r00_wave7_20261205/trackA_e1_v3/logs/fp_audit/fp_audit_v3_final.txt`, verified on disk):**
   - `FUNCTIONS 176`, `INSTRUCTIONS 81578`, `FP_INSTRUCTIONS 477`, `FP_FUNCTIONS 8`, **`EXACT_PATH_FP_FREE YES`**.
   - The `21` `static` functions tagged `V3_EXACT` (`__attribute__((noinline))`) emit `24` Mach-O symbols (including the 3 template instantiations `frame_v3_ok<2,7,11>` and the nested lambda inside `sylv_pair_ok`): `is_prime64`, `factor64`, `hilb`, `xpiv_build`, `border_minor_mpz`, `border_minor_i128`, `border_minor`, `corank0_sq_ok`, `w15_parent`, `w15_child`, `w15_matrix_verdict`, `adj_i128`, `dotA`, `sylv_pair_ok` (+ lambda), `run_gate0`, `v3_exact_row`, `sylv_filter`, `frame_v3_ok<2,7,11>`, `factor_mpz`, `hilb_mpz`, `w15_matrix_verdict_mpz`. Every one of the `24` symbols has **`0` FP instructions**.
   - The `1` flagged instruction in `enumerate_rows<7>` was inspected via `otool -tvV` (`audit_e1_v3_criteria/REPORT.md` §1.2) and confirmed to be `fmov d3, d2` followed by `fmov w7, s3` (register bit copy, zero FP arithmetic).
   - The remaining `476` FP instructions lie exclusively in the `7` inherited v2 outward-rounded interval, self-test, and timer functions: `_main` (`112`), `decide_iv` (`92`), `try_interval_cholesky_pd` (`84`), `finish_interval` (`83`), `parent_factor` (`48`), `iv_div(Iv, Iv)` (`33`; mangled `__ZL6iv_div2IvS_`), and `Fact::Fact` (`24`).
2. **`engine1_d1_v3_gcc` on `omarchy` x86-64 (deployment audit `logs/fp_audit_e1_v3_x86_20261206T224128Z.txt`, re-run on 2026-12-09 into `logs/fp_audit_closure_20261209T124005Z/fp_audit_engine1_d1_v3_gcc.txt` with `code/deploy_run1_kit/fp_audit_x86.py`, SHA-256 `da7e4789…edee9`, same as the local copy):**
   - **`EXACT_PATH_FP_FREE YES`** — `0` x87/SSE/AVX/AVX-512/FMA FP arithmetic instructions across all `21` `V3_EXACT` functions (including GCC `.isra`/`.constprop`/`.cold` clones, template instantiations, and nested lambdas). Re-run 2026-12-09: `fp_audit_rc=0`, `EXACT_PATH_FP_FREE YES`. The non-`V3_EXACT` FP arithmetic sits in `9` functions: `finish_interval` (49), `interval_random_test` (42), `decide_iv` (35), `expand_orbit<7>` (33), `main` (27), `iv_mul` (18), `iv_sqrt` (18), `border_self_test` (15), `try_interval_cholesky_pd` (13). These are the interval fast path, its inlined call sites, and the self-tests. An independent raw-mnemonic count over the whole binary (`FP_AUDIT_SUMMARY.txt`; 100,885 instructions) finds `0` FMA (`vfmadd*`/`vfmsub*`) instructions.
3. **`engine2_d1_v5b` (exact integer engine):**
   - Pure integer `__int128` + GMP Bareiss throughout search and controls. On macOS ARM64 (`otool -tV` / `nm -u`, Note 84 §3.1 for v5; v5 → v5b adds only `--no-w15-corank2` and a counter per `trackB_crit3/REPORT.md` §4.4): `0` FP arithmetic instructions, `0` FP runtime symbols.
   - **x86-64 binary audit on omarchy (2026-12-09; binary only, no source or engine2 log opened):** `objdump -d -C build/engine2_d1_v5b_gcc` gives `87,600` instructions. The raw-mnemonic regex for x87, SSE/AVX FP arithmetic, compares, conversions, FP-bitwise, FMA and MXCSR (`FP_AUDIT_SUMMARY.txt`) matches only `53` `shufps` instructions: lane shuffles that GCC emits for integer data movement, with no arithmetic. There are `0` x87, `0` `*ss`/`*sd`/`*ps`/`*pd` arithmetic, `0` `cvt*`, `0` `comis*`, `0` FMA and `0` `ldmxcsr`/`stmxcsr`. `fp_audit_x86.py`, run on this binary, reports `0` functions with `FP_ARITH_FAIL`. Its `EXACT_PATH_FP_FREE NO (21)` / rc 1 only means that the 21 Engine 1 `V3_EXACT` symbol names do not exist in Engine 2, so that verdict does not apply. The undefined dynamic symbols include `__gmpz_sqrt`, `__gmpz_fdiv_q_2exp`, `__gmpz_mul_2exp` and `__gmpz_tdiv_q_2exp` (integer GMP) and no libm FP routine.

4. **`engine1_d1_v2_gcc` (Run 1 Part A binary), added in the 2026-12-09 pass (`FP_AUDIT_SUMMARY_v2.txt`):** `79,646` instructions and `0` FMA instructions. Scalar FP arithmetic appears only in `main` (62), `finish_interval` (39), `decide_iv` (27), `expand_orbit<7>` (26), `iv_mul` (14), `iv_sqrt` (14), `border_self_test` (12) and `try_interval_cholesky_pd` (10), the same interval/self-test family as v3. All `462` Part A summary logs print `SELFTEST ok max_bits 29 bigint 0` and `uncertified_float_rejects 0` (recounted). v2 has no `V3_EXACT` tagging, so no per-function exact-path verdict exists for it.

### 2.3 Outward-Rounded IEEE-754 Interval Soundness (`engine1_d1_v3`)

Audited line-by-line in `scratch/r00_wave7_20261205/audit_e1_v3_criteria/REPORT.md` §1.2:

- **Runtime rounding verification:** Every run executes `rounding_self_test()`, `interval_random_test()` (`5,000` random interval operations checked against exact `__int128` rationals), and `border_self_test()` (`200` random rank-deficient Gram matrices checking `decide_iv` and `try_interval_cholesky_pd` against exact Bareiss). `run_search()` calls `require_round(FE_UPWARD, "search")` (verifying `fesetround` + `fegetround` with compiler memory barriers `asm volatile("" ::: "memory")`).
- **Primitive soundness (`Iv{nl, hi, ok}` representing $[-nl, hi]$ under $\nabla_\uparrow$):**
  - `iv_add`: $\nabla_\uparrow(a.\text{nl} + b.\text{nl})$ and $\nabla_\uparrow(a.\text{hi} + b.\text{hi})$ are outward-rounded; every interval built from integer inputs encloses a finite real $x$, preventing $+\infty + (-\infty) = \mathrm{NaN}$.
  - `iv_inv`: rejects $0 \in [lo, hi]$ and `NaN` (`if (!(lo > 0.0 || hi < 0.0)) return {}`); computes $hi = \nabla_\uparrow(1/lo)$ and $nl = \nabla_\uparrow(-1/hi) = -\nabla_\downarrow(1/hi)$.
  - `iv_sqrt`: rejects $lo < 0$, `NaN`, or $hi < lo$; bounds $\sqrt{lo}$ below via `neg_quot = barrier((-lo) / s_up)` $= \nabla_\uparrow(-lo / \nabla_\uparrow(\sqrt{lo})) \ge -\sqrt{lo}$ and checks `lower <= su`.
  - `iv_mul`: evaluates all 4 products and negated products upward; any `NaN` or `!ok` is conservative because `decide_iv` and `try_interval_cholesky_pd` treat failed comparisons as inconclusive and fall back to exact Bareiss.
- **Decision rule (`decide_iv` / `try_interval_cholesky_pd`):** Runs exact `i128` kernel check $K^\top c = 0$ first (with `verify_exact_kernel` checking $M k = 0$ on every parent). Rejects **only** on strictly certified `sch.hi < 0.0` (non-PSD) or `sch.lo() > 0.0 && r >= rmax` (rank $> r_{\max}$); accepts **only** on `sch.lo() > 0.0 && (nf == 0 || ker_exact_ok)`. Every other outcome (`-1`) falls back to exact integer Bareiss (`bareiss_i128` → `U256` → arbitrary-precision `Big`).

### 2.4 Integer Overflow Bounds at $m = 7$ (`engine1_d1_v3`)

By Cauchy–Binet and Hadamard's inequality on PSD Gram submatrices $M = V^\top V$ with diagonal $d$, every $k \times k$ minor satisfies $|\det(V_I^\top V_J)| \le d^k$. At $m = 7$: `sS` has $d = 10$, $r_{\max} = 15$ ($D_k \le 10^{15} \approx 2^{49.83}$); `sQ` has $d = 5$, $r_{\max} = 15$ ($D_k \le 5^{15} < 2^{35}$); `rS` has $d = 10$, $r_{\max} = 20$ ($D_k \le 10^{20} < 2^{67}$); `rQ` has $d = 50$, $r_{\max} = 20$ ($D_k \le 50^{20} < 2^{113}$).

| Arithmetic Path (`engine1_d1_v3.cpp`) | Integer Type(s) | Exact Upper Bound ($m = 7$) | Guard / Fallback | Silent Overflow? |
|---|---|---|---|---|
| `St<7>`, `Gen<7>::rec`, `l345_extend`, `f7_extend`, `mod49/343` | `int8_t`, `int16_t`, `int`, `int64_t` | `|rsum| ≤ 252`; mod-49/343 sums `≤ 213,408` | Exact by finite domain | **No** |
| `verify_exact_kernel` & `decide_iv` kernel dot | `i128` | `|dot| ≤ 21·50·2⁶⁰ < 2⁷¹` | `kKerLim = 1LL << 60` | **No** |
| `bareiss_i128`, `parent_factor`, `xpiv_build`, `border_minor` | `i128` + `U256` → `Big` / GMP `mpz_t` | PSD minors `≤ 2¹¹³`; non-PSD `rQ` border `≤ 2¹⁴⁷` | `elim_ff` `≤ 2¹²⁵` → `U256` → `Big` / GMP redo (`rem == 0` assertion) | **No** |
| `corank0_sq_ok` | GMP `mpz_t` | Unbounded | `die()` if `det ≤ 0` | **No** |
| `d_as_i64`, `w15_parent`, `w15_child`, `hilb`, `jacobi64` | `int64_t`, `u64`, `u128` | `M_sS` minors $D_k \le 10^{15} \ll 2^{62}$ | `d_as_i64` aborts (`die()`) if $v \notin (0, 2^{62}]$ | **No** |
| `adj_i128`, `sylv_filter` (`Acy`, `qy`, `Dy`, `dotA`, `Dx`) | `i128` + `U256` | `sS` `|Dx|, |Dy| < 2⁶²`; `sQ` `< 2⁴⁵` | Checked `elim_ff`/`mul3`/`add_i`; `die()` on overflow | **No** |
| `sylv_pair_ok` (`N = Dx·Dy − B²`, `D15 = N / D`) | `i128` → GMP `mpz_t` | `|B| < 2⁶²`; `N` and `N / D` in unbounded GMP | Exact `mpz_tdiv_qr` `rem == 0` (`die()`); `d_as_i64` (`die()`) | **No** |

Empirical extrema across all 24 `cal24` blocks (`trackA_e1_v3/logs/parity_v3_fast/`): `max_bits = 80`, `fb_bigint = 0`, `xpiv_mpz = 0`, `mpz_border = 0`, `unfactored = 0`, `uncertified_float_rejects = 0`.

### 2.5 Non-Blocking Forensic Advisories (Recorded for Honesty)

Per `audit_e1_v3_criteria/REPORT.md` §1.4, none of the following affects mathematical soundness:

1. `uncertified_float_rejects 0` (`engine1_d1_v3.cpp` line 5658) is a hardcoded print literal; its truth rests on the code audit showing no uncertified FP reject exists anywhere in the translation unit.
2. Inside `w15_parent` (line 2758), if `factor64` ever failed to split a parent minor $D_k$, `wp.unfactored = true` is set without incrementing `g_unfactored`, and downstream `w15_child`/`sylv_pair_ok` do not re-check `wp.unfactored`. At $m = 7$, every parent minor satisfies $D_k \le 10^{14}$, so every composite cofactor $> 1000$ has a prime factor $\le 10^7$ (prime squares are split by `isqrt64` before Pollard rho with 199 polynomials and no iteration cap). Observed: `0` unfactored across `186,328,845` `cal24` `factor64` calls and `0` across `55,737` Gate 0 cases.
3. `rho_split` `(mulmod64(v, v, n) + c) % n` cannot overflow because `d_as_i64` caps $n \le 2^{62} \ll 2^{64} - 200$; `mul_i`/`Big::from_i128` unary negation cannot hit `INT128_MIN` because $|v| \le 2^{126}$; `run_search` restores `FE_TONEAREST` at exit without re-checking `fegetround() == FE_UPWARD` (standard libc/GMP calls do not modify MXCSR/FPCR).

---

## 3. Criterion 2 — Two Independent Implementations and Exhaustive Runs

### 3.1 Clean-Room Independence and Algorithmic Formulation

- **Engine 1 (`engine1_d1_v2.cpp` for Part A; `engine1_d1_v3.cpp` for Part B):** Outward-rounded IEEE-754 interval Cholesky/Schur CD08 fast path with exact `__int128`/GMP fallback, eager `rS`/`rQ` filtering, direct carried-row `sylv_filter` (v3), developed strictly clean-room from `engine1_d1_v2.cpp` with zero inspection of `engine2*` sources.
- **Engine 2 (`engine2_d1_v5b.cpp`):** Pure integer `__int128` + GMP Bareiss (zero FP arithmetic), lazy `rS`/`rQ`, `carry-mate`, `r11-rref` pins, written as an independent translation unit with zero shared source files or libraries.
- **Honest scope note on behavioral alignment (`trackA_e1_v3/REPORT.md` §3, §8):** Three specification details of `Sylvester2_Mate` in `engine1_d1_v3.cpp` (disabling inline F7 RREF equations inside the mate-$y$ candidate enumeration, applying PSD/rank-cap tests at all parent ranks $r \ge 1$, and enforcing the square-class determinant condition $d = 1$ at rank 15) were aligned against Engine 2's black-box `R`-lines without inspecting Engine 2's code. All three follow directly from the mathematical definitions (dropping F7 equations in $y$ is a sound relaxation; PSD/rank $\le r_{\max}$ and $d = 1$ are proved necessary conditions).

### 3.2 Run 2 (`runs/run2_e2v5b_d1`, `engine2_d1_v5b_gcc`) — COMPLETED & AUDITED (`EXPLORED`)

The run totals below were recomputed on 2026-12-09 by `verify_r00_full_2848.py` and checked a second time with an independent `awk` pass over `runs/run2_e2v5b_d1/summary.tsv`. `RUN2_SNAPSHOT.sha256` verified `2,849/2,849`. Wall-time and rate figures are carried over from the handoff and were not recomputed.

- **Closure audit:** `RUN2_AUDIT_STATUS PASS` (`logs/run2_closure_audit_final.txt`).
- **Snapshot:** `runs/run2_e2v5b_d1/RUN2_SNAPSHOT.sha256` (`2,849` entries: `2,848` block logs + `summary.tsv`).
- **Global totals:** **`2,848 / 2,848` blocks**, `failures = 0`, **`survivors = 0`**, `490,861,203` nodes, `1,108,914.25` CPU-s (`308.03` CPU-h), `69,409.56` wall-s (`19.28` h), `7,072.0` nodes/s.
- **Integrity counters:** `unfactored_large_cofactors = 0`, `w15_r13_kill_verdicts = 0`, zero `.tmp`/`.err` files.

| Stratum | Blocks | Run 2 Nodes (`engine2_d1_v5b_gcc`) | Run 2 CPU-h | Survivors |
|---|---:|---:|---:|---:|
| `star` | `1,089` | `160,263,259` | `97.08` | `0` |
| `single_arc` | `1,178` | `179,851,181` | `111.54` | `0` |
| `kneser0` | `581` | `150,746,763` | `99.41` | `0` |
| **Total** | **`2,848`** | **`490,861,203`** | **`308.03`** | **`0`** |

### 3.3 Run 1 Part A (`runs/run1_e1_d1`, `engine1_d1_v2_gcc`) — IMMUTABLE ARCHIVE (`EXPLORED`)

Run 1 Part A figures recomputed on 2026-12-09 (verifier and `awk`):

- **Coverage:** **`462` blocks** (`8` `star` / `42,017,160` nodes, `8` `single_arc` / `48,756,094`, `446` `kneser0` / `7,047,859,391`), `7,138,632,645` nodes, **`survivors = 0`**, `uncertified_float_rejects = 0`, `1,517.39` CPU-h.
- **Immutability snapshot:** `runs/run1_e1_d1/SNAPSHOT_20261205.sha256` (`646` files verified OK). This directory is kept strictly read-only.
- **Provenance hygiene (corrected 2026-12-09):** The draft said `205`. **The claim is false according to the current state of the repository.** `run1_e1_d1/blocks/` holds `758` `.log` files: the `462` summary blocks plus `296` others, and also `2` leftover `.tmp` files (`b_2712.tmp`, `b_2713.tmp`). `120` files in the directory are not listed in `SNAPSHOT_20261205.sha256`. Their mtimes run from 2026-12-01 to 2026-12-09 09:12. They come from the Mac launchd agent `~/Library/LaunchAgents/com.conway.r00.mac.overnight.plist`, which is still loaded: it runs `~/conway_r00_overnight/code/run_mac_overnight.py` at 01:00 with 6 workers and `rsync --ignore-existing` into this directory. Its last run reports `total_done=296/1170`. The `462` snapshot files and `summary.tsv` verify unchanged, so Part A data is intact, but the directory is not immutable in practice. The agent was not modified in this pass. Unloading it is recommended. The original sentence about the older Mac-origin `conway_r00_overnight` logs (now `296`) holds in substance: they are **not** in `summary.tsv`, they are excluded from Part A, and their bids are re-run on `omarchy` by `engine1_d1_v3_gcc` inside Part B.
- **Cross-check vs. Run 2 (`462/462`):** `462/462` `survivors = 0`, **`462/462` exact `D0/D1/D2` match**, and `v2_nodes >= v5b_nodes` on all `462/462` blocks (expected, since `v2` lacks `Corank0_Sq`, `MsSExactSquare`, `W15`, and `Sylvester2_Mate`).

### 3.4 `engine1_d1_v3` Pre-Flight Gates and `cal24` Parity (macOS ARM64 & `omarchy` x86-64)

- **Source identity (verified on disk):** `scratch/r00_wave7_20261205/trackA_e1_v3/engine1_d1_v3.cpp` (`6,058` lines), SHA-256 `fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c`.
- **Pre-flight gates (passed identically on local macOS ARM64 Clang — verified on disk in `trackA_e1_v3/logs/` — and on `omarchy` x86-64 GCC 16 — re-read on omarchy 2026-12-09: `controls_e1_v3_gcc_20261206T224128Z.log` `CONTROLS_PASS 80 80`, `POSITIVE_FRAMES_V3_PASS 35 35`, `EXIT 0`; `gate0_e1_v3_gcc_20261206T223847Z.log` `GATE0_TOTAL 55737 UNFACTORED 0`, rank 14 `53278`/`0` mismatches, rank 15 `2214`/`0`, rank 13 `245`/`63`, `EXIT 0`):**
  - Built-in controls (`controls_v3_final.log`; `omarchy:logs/controls_e1_v3_gcc_20261206T223847Z.log`): `SELFTEST ok`, `CONTROLS_PASS 80 80`, `POSITIVE_FRAMES_V3_PASS 35 35`, `EXIT 0`.
  - Gate 0 (`gate0_v3_final.log`; `omarchy:logs/gate0_e1_v3_gcc_20261206T223847Z.log`): `55,737` matrices, `UNFACTORED 0`, rank-14 `53,278/53,278` (`0` mismatches), rank-15 `2,214/2,214` (`0` mismatches), rank-13 `245` cases (`63` `v3=1, qf=0`, expected since corank-2 `W15` is disabled), `int64` cross-check `55,641/55,641` (`0` disagreements).
  - ASan + UBSan (`trackA_e1_v3/logs/asan_ubsan.log`, macOS): `0` findings across controls (`80/80`, `35/35`) and full runs of `b_1089`, `b_2267`, `b_0544`.
- **Full `cal24` parity (`24/24` blocks):**
  - Local macOS ARM64 (`trackA_e1_v3/logs/parity_v3_fast/summary_24.md`, verified on disk) and `omarchy` x86-64 (`runs/cal24_e1v3_omarchy/`, `logs/cal24_parity_e1_v3_20261206T224128Z.txt`, `CAL24_PARITY_STATUS PASS`, re-read 2026-12-09):
    - **`24/24` `survivors = 0`**, `0` timeouts, `0` errors, `0` `uncertified_float_rejects`, `0` `unfactored`.
    - **`16/24` bit-for-bit full `R`-line `MATCH`** with `engine2_d1_v5b` (`b_0000`, `b_0272`, `b_0544`, `b_0816`, `b_0952`, `b_1089`, `b_1236`, `b_1678`, `b_1825`, `b_2267`, `b_2339`, `b_2412`, `b_2484`, `b_2557`, `b_2630`, `b_2775`).
    - **`8/24` strictly more conservative in `engine1_d1_v3`** (`b_0136` `+61`, `b_0408` `+8`, `b_0680` `+6`, `b_1383` `+11`, `b_1530` `+18`, `b_1972` `+8`, `b_2119` `+1`, `b_2702` `+2`): `+115` extra dead `D3` leaves across `4,295,500` Run 2 nodes (`4,295,615` v3 nodes, `+0.0027%`), with **`24/24` exact `D0, D1, D2, D4, D5, D6, D7` match** (`0` extra `D4` children).
    - Aggregate `omarchy` `v3/v5b` wall ratio: `3.17×` (`2.38×–2.67×` on the largest blocks).

### 3.5 Run 1 Part B (`runs/run1_e1v3_d1`, `engine1_d1_v3_gcc`) & Full `2,848/2,848` Cross-Pool Audit — DONE 2026-12-09

- **Queue specification:** `2,386` remaining blocks (`1,081` `star`, `1,170` `single_arc`, `135` `kneser0`), disjoint from Run 1 Part A (`462` blocks), union `== {0..2847}`, LPT-ordered descending by Run 2 `time_s` (`222.55` remaining Run 2 CPU-h).
- **Invocation:** `run_r00_pool_v5.py --binary build/engine1_d1_v3_gcc --bids-file data/run1_remaining_lpt_bids.txt --mode D1 --order d1 --workers 16 --extra-flags "--msS-exact-sq --hasse-w15-full --no-w15-corank2"`.
- **Completion (verified 2026-12-09):** pid `268107` is gone and no engine process is running. Final line of `logs/run1_e1v3_d1.out`: `done=2386/2386 failures=0 total_nodes=361,028,990 total_survivors=0 total_cpu_s=3194886.43 wall_s=205180.56 effective_rate=1759.6 n/s`. `summary.tsv` has `2,387` lines.

#### Run 1 Part B Final Summary (recomputed from `runs/run1_e1v3_d1/summary.tsv` and the `2,386` block logs)

| Stratum | Blocks | Run 1 Part B Nodes (`engine1_d1_v3_gcc`) | Run 1 Part B CPU-h | Survivors | Integrity (`EXIT 0`, `SELFTEST ok`, `unfactored=0`, `uncertified_float_rejects=0`) |
|---|---:|---:|---:|---:|---|
| `star` | `1,081` | `159,312,844` | `399.46` | `0` | all pass (see total row) |
| `single_arc` | `1,170` | `178,594,947` | `428.64` | `0` | all pass |
| `kneser0` | `135` | `23,121,199` | `59.36` | `0` | all pass |
| **Total (Part B)** | **`2,386`** | **`361,028,990`** | **`887.47`** | **`0`** | **`2,386/2,386` logs contain `EXIT 0` and `SELFTEST ok`; `2,386` × `unfactored 0`, `2,386` × `uncertified_float_rejects 0`, `2,386` × `fb_bigint 0`; `max_bits` ≤ `82` (one block at 82, 193 at 80); `0` non-log files; `RUN1_V3_SNAPSHOT.sha256` written with `2,387` entries, SHA-256 `e5eec84f…63e4d`, `sha256sum -c` OK** |

#### Exhaustive `2,848 / 2,848` Cross-Pool Comparison Table

Command (omarchy, `~/conway_kit/r00_phase7_20261130`, 2026-12-09, rc `0`):
`nice -n 10 python3 -I -B code/closure_kit/verify_r00_full_2848.py --run1-parta-dir runs/run1_e1_d1 --run1-partb-dir runs/run1_e1v3_d1 --run2-dir runs/run2_e2v5b_d1 --meta data/r00_all_2848_meta.tsv --partb-bids-file data/run1_remaining_lpt_bids.txt --verify-parta-snapshot runs/run1_e1_d1/SNAPSHOT_20261205.sha256 --verify-run2-snapshot runs/run2_e2v5b_d1/RUN2_SNAPSHOT.sha256 --allow-extra-parta-disk-logs --write-partb-snapshot runs/run1_e1v3_d1/RUN1_V3_SNAPSHOT.sha256 --write-report logs/full_2848_closure_audit_20261209T123050Z.txt`
The verifier script has SHA-256 `16fafa6b3e94bcc9…c000`, identical on the Mac and on omarchy. Its tests passed on the Mac: `21` (verifier) + `4` (bundle builder). Report: `FULL_2848_AUDIT_STATUS PASS`, SHA-256 `c6c8ea3adfd939f6d3fe2b50a52ad45e80788fbdff7f0e64e4c6d7b7f131febd`. A byte-identical copy was saved as `logs/full_2848_cross_pool_audit.txt`, the name the bundle builder expects. An independent `awk` recount of the three `summary.tsv` files reproduces every total and stratum. The union of Part A and Part B bids is `{0..2847}`, with `0` gaps and `0` duplicates.

`--allow-extra-parta-disk-logs` is needed because of the `296` extra Mac logs in `run1_e1_d1/blocks/` (§3.3). Those logs are not used.


| Partition | Blocks | Engine 1 Binary | Engine 2 Binary | Survivors (E1 / E2) | Depth-Histogram Agreement | Exact Bit-for-Bit `R`-Line Matches | Conservative Extra Dead `D3` Blocks |
|---|---:|---|---|---|---|---:|---:|
| Run 1 Part A vs. Run 2 | `462` (`8` / `8` / `446`) | `engine1_d1_v2_gcc` | `engine2_d1_v5b_gcc` | `0` / `0` | `462/462` exact `D0,D1,D2`; `v2_nodes >= v5b_nodes` on `462/462` | n/a (v2 lacks v3 cuts) | n/a |
| Run 1 Part B vs. Run 2 | `2,386` (`1,081` / `1,170` / `135`) | `engine1_d1_v3_gcc` | `engine2_d1_v5b_gcc` | `0` / `0` | `2,386/2,386` exact `D0,D1,D2,D4..D7` and `e1_D3 >= e2_D3` (verifier rule) | `1,844 / 2,386` (exact hash, nodes, maxd) | `542 / 2,386`; total `+34,816` dead `D3` leaves; maximum `+9,571` (bid `2826`); v3/v5b CPU ratio `3.99×` |
| **Disjoint Union** | **`2,848` (`{0..2847}`)** | **Engine 1 (`v2 ⊔ v3`)** | **Engine 2 (`v5b`)** | **`0` / `0`** | **`2,848/2,848` verified, `0` failures** | **`1,844`** (Part B only; Part A not comparable) | **`542`** (Part B) |

- **Observation on the size of the `D3` deltas:** on `cal24` the largest conservative delta was `+61`. On the full Part B pool the largest is `+9,571` (bid `2826`), and the total is `+34,816` over `542` blocks. This is allowed by the verifier rule (`D4..D7` exact, `e1_D3 >= e2_D3`). It means that at depth 3 Engine 1 v3 keeps leaves that Engine 2 prunes, and the extra leaves die without creating any `D4` child. The figure is recorded here because the `cal24` sample understated how large the delta gets. The per-block agreement is therefore exact at `D0..D2` and `D4..D7` and an inequality at `D3`. It is not bit-for-bit on all `2,848` blocks.
- **Part A versus Run 2:** the comparison is weaker by design: exact `D0..D2` on `462/462` and `v2_nodes >= v5b_nodes` on `462/462`. v2 lacks the v3/v5b cuts, so deeper histograms are not comparable. Both engines report `0` survivors on every one of the `2,848` blocks.

---

## 4. Criterion 3 — Audited Mathematical Reduction and Independent Catalog

### 4.1 Lean 4 Formalization Stack (Including the Six New `R00CV*` Modules in Commit `4b22ff8`)

The mathematical reduction of every active pruning cut rests on two layers of verified Lean 4.33.1 modules (zero `sorry`, zero `sorryAx`, zero custom axioms):

1. **Pre-Wave-7 Lean foundation (Notes 77, 80–84, all committed prior to `4b22ff8`):**
   - `Conway/Z2Quotient.lean`, `Conway/Z2CD08.lean`, `Conway/Z2BlockUnion3.lean`, `Conway/Z2SingleArc.lean`, `Conway/Z2BaseAB.lean`, `Conway/Z2KNonEmptyReduction.lean`: quotient laws `(U)/(S)/(Ue)/(So)`, CD08 idempotents & PSD/rank contradictions, `bu3`, `single_arc`, `arc_partner`, `a1_star_cross`, `b1_not_five`, `pair_bounds_US` — **PROVED (choice-free)** (`⊆ [propext, Quot.sound]`).
   - `Conway/Z2D1Reduction.lean` (`28` theorems) & `Conway/Z2R00CombCuts.lean` (`112` theorems, Note 80): hierarchy tiers `star < single_arc < kneser0_C4 < kneser0_noC4`, `L3–L5`, signed line-0 stabilizer action `SignedSym`, and depth-0/depth-1 orbit reduction `d0_reduce`, `d1_reduce`, `d01_chain` — **PROVED (choice-free)** (`⊆ [propext, Quot.sound]`).
   - `ConwayLattice/ConwayLattice/{QuadraticGaussSumSign,EvenOrthSublattice,DiscriminantGroupMilgram,VanDerBlij,R13Oddity,R13QuadSumF7,R13Bridge,R13Downstream,R13}.lean` (`M1–M9`, `166` public declarations, Note 81): Milgram's formula, van der Blij's theorem, `R13`, `R13+Leg`, `Leg49`, `Rank2_49`, unconditional `Val7_Odd`, and $r = 12$ $O(49)$ invariance on `QuotientSystem Q S` — **PROVED (classical)** (`152` `[propext, Classical.choice, Quot.sound]`, `14` choice-free).
   - `ConwayLattice/ConwayLattice/Corank0SqBridge.lean` (`16` public declarations, Note 82): `Corank0_Sq` on all four projectors and Sylvester $2 \times 2$ mate-pair border identities — **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`).
   - `ConwayLattice/ConwayLattice/{MsSExactSquare,MsSHasse2Adic,MsSHasseW15Bridge}.lean` (`13 + 13 + 7 = 33` declarations, Note 83): exact perfect-square minor law on `M_sS`, 2-adic odd unimodular diagonalisation, and rational congruence to `W15` at coranks 0 and 1 — **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`).
   - `ConwayLattice/ConwayLattice/{BareissTelescoping,HasseWittInvariance,HilbertReciprocity,HilbertReciprocityW15}.lean` (`55 + 18 + 20 + 9 = 102` declarations, Note 84): formula-defined Hilbert symbol `hilbertSym`, Witt chain invariance, Hilbert reciprocity, and `pivot15_leadingMinors_hasse` / `pivot14_leadingMinors_hasse` — **PROVED (classical)** (`98` classical, `4` choice-free).

2. **Six new Wave 7 `R00CV*` modules closing all remaining Track B Criterion 3 mathematical gaps (committed in `4b22ff8`, verified sequentially in `scratch/r00_wave7_20261205/trackC_crit3/logs/final_lean_audit.log`):**

| Module (SHA-256 prefix, verified on disk) | Lines | Theorems | Warnings / Errors / `sorryAx` / Non-std | Exact Axiom Sets & Taxonomy (`final_lean_audit.log`) | Mathematical Gap Closed |
|---|---:|---:|---|---|---|
| `Conway/R00CVQuotient.lean` (`bf77f884`) | 155 | 7 | `0 / 0 / 0 / 0` | **PROVED (choice-free):** 6 × `[propext, Quot.sound]`, 1 × none (`pm_mul3`) | Quotient-level `A3` (`a3_half`, `a3_quot`) and completed-line even-cycle theorem (`g_pm_E`, `line_step`, `line_cycle_even`, `no_odd_line_cycle`) |
| `Conway/R00CVReduce.lean` (`04aa2736`) | 292 | 14 | `0 / 0 / 0 / 0` | **PROVED (choice-free):** 4 × `[propext]`, 8 × `[propext, Quot.sound]`, 1 × `[Quot.sound]` (`bestAux_mem`), 1 × none (`bestOf_isSome`) | Formal model of `reduce_by` (`dedupKeep_cover`, `reduceBy_cover`, `keyEq_of_codeKey`, `hcov_of_reduceBy`, `presI_of_inStab`) |
| `ConwayLattice/ConwayLattice/R00CVArith.lean` (`d05f97e1`) | 244 | 17 | `0 / 0 / 0 / 0` | **3 PROVED (choice-free):** `newton_ring` `[propext]`, `div7_congr`, `minor2_scale` `[propext, Quot.sound]`; **14 PROVED (classical):** `[propext, Classical.choice, Quot.sound]` | Hensel inversion 7→49→343 (`newton_ring`, `newton_step_reduced`, `right_inv_of_left_inv_mod`), border determinant identities (`det_border`, `det_border1`, `det_border2_isotropic`, `neg_sq_mul_qr_nonsquare`), mod-$7^k$ Schur scaling |
| `ConwayLattice/ConwayLattice/R00CVCert.lean` (`649b2709`) | 129 | 6 | `0 / 0 / 0 / 0` | **6 PROVED (classical):** `[propext, Classical.choice, Quot.sound]` | Bordered adjugate & kernel negative-quadratic-form certificates (`bord_mulVec`, `quad_bord`, `quad_border_adj`, `quad_border_adj_neg`, `quad_border_ker`, `quad_border_ker_neg`) |
| `ConwayLattice/ConwayLattice/R00CVQuadIndex.lean` (`1c762e72`) | 225 | 19 | `0 / 0 / 0 / 0` | **19 PROVED (classical):** `[propext, Classical.choice, Quot.sound]` | Reindexing bridge from bordered certificates to `Z2CD08.quad` (`sumI_eq_sum`, `quad_eq_dot`, `quad_eq_bord`, `exists_quad_neg_of_{dx,ker}`, `adj_cert`, `adj_symm`, and all 12 `no_sys_of_{dx,ker,det}_{sS,rS,sQ,rQ}`) |
| `ConwayLattice/ConwayLattice/R00CVSchurBridge.lean` (`0b569530`) | 503 | 23 | `0 / 0 / 0 / 0` | **23 PROVED (classical):** `[propext, Classical.choice, Quot.sound]` | Rank-11/12/13 border rejections (`no_nonsingular_principal`, `r11_border_reject`, `r12_border_reject_nonsq`, `kernel_reject`, `r13_schur_nonzero_reject`, `r13_parent_nonsq_reject`) and normalized `codeSchur` mod-49/343 bridges (`code_{leg49,rank2_49}_r{12,13}`, `code_val7_{diag,pair}_r13`) |
| **Total (`4b22ff8`)** | **1,548** | **86** | **`0 / 0 / 0 / 0`** | **24 PROVED (choice-free) + 62 PROVED (classical)** | Zero remaining unproved mathematical cuts in Run 1 or Run 2 |

### 4.2 Active Rule-Group Mapping (`engine1_d1_v3.cpp` & Engine 2 Correspondence)

Direct first-principles audit of all `15` active rule groups in `engine1_d1_v3.cpp` (`audit_e1_v3_criteria/REPORT.md` §2.2); the parallel 26-row audit of `engine2_d1_v5b.cpp` (with row 15 `inline-zker` and corank-2 `W15` OFF) is recorded in `trackB_crit3/REPORT.md` §1 and `trackC_crit3/PROOFS.md` §1–§9:

| ID | Active Rule Group | `engine1_d1_v3.cpp` Functions & Lines | Lean Theorem(s) & Taxonomy | Guard-Match Audit |
|---|---|---|---|---|
| **R0-1** | Root $\mathbb{F}_7$ rank $\le 13$ & rank-13 QR mod 7 | `search_root` 4750–4755 → `attach_f7`, `f7_extend` | `R13Bridge.r13_principal_submatrix_rank_le`, `R13Downstream.r13_leg_pivot_qr7`, `R00CVSchurBridge.{no_nonsingular_principal,r13_parent_nonsq_reject}` — **PROVED (classical)** | Exact (`MsSMat`, QR `{1,2,4} mod 7`); vacuous at $n = 12$. |
| **R0-2** | Root 7-adic `Leg49`, `Rank2_49`, `Val7_Odd` | `build_mod49_state` 1925–2016, `check_mod49_343_matrix` 2019–2057 | `R00CVArith.{newton_ring,newton_step_reduced,right_inv_of_left_inv_mod}`, `R00CVSchurBridge.code_{leg49,rank2_49}_r{12,13}`, `code_val7_{diag,pair}_r13` — **PROVED (classical)** (`newton_ring` **choice-free**) | Exact; `Val7_Odd` strictly gated on `ms.has343 && ms.r == 13 && k >= 1`. |
| **R0-3** | Canonical line-0 hierarchy tier & `no_c4` | `compute_hier` 2992–3021 | `Z2D1Reduction.{exists_min_lineTier,hier_consequences_of_min,hasStar_iff,hasK1_iff,hasC4_iff}`, `Z2R00CombCuts.exists_line0_min` — **PROVED (choice-free)** | Exact (`no_c4` never set on `single_arc`). |
| **R1-1** | Line-0 stabilizer `Stab(r0)` | `compute_stab_r0` 4050–4094, `build_sym_elem` 3982–4022 | `Z2R00CombCuts.{SignedSym.act_preserves,stab_filter_agree,mkSym_line0}` — **PROVED (choice-free)** | Exact ($S_6 \times \{0,1\}^7$ covers 46,080-element group twice; harmless). |
| **R1-2** | Depth-0 `M0` & Depth-1 `M1` symmetry reduction + `dyn_tri_after` | `search_root` 4816–4894, `reduce_by` 4101–4128, `dyn_tri_after` 3951–3975 | `Z2R00CombCuts.{d0_reduce,d1_reduce,d01_chain}`, `R00CVReduce.{reduceBy_cover,keyEq_of_codeKey,hcov_of_reduceBy,presI_of_inStab}` — **PROVED (choice-free)** | Exact match to 84-byte `codeKey`; identity always included; `dyn_tri_after` is a bijection of remaining 29 orbits. |
| **R2-1** | Row-enumeration domains (`Q`, `S`, `KEmptyQ`, unique partner, row sum, `(Ue)`/`(So)`, D1 `hier`) | `enumerate_rows<7>` 3410–3477, `Gen<7>::rec` 3300–3308 | `Z2R00CombCuts.{sys_le2,sys_Srange,sys_QS,KEmptyQ,mate_char,Mq_mate,two_unique,sys_row,sys_Ue,sys_U,sys_So,line_card,l3_w}`, `Z2D1Reduction.hier_consequences_of_min` — **PROVED (choice-free)** | Exact. |
| **R2-2** | Inline right-to-left $\mathbb{F}_7$ RREF equations | `enumerate_rows<7>` 3489–3566, `Gen<7>::rec` 3280–3294 | `R00CVSchurBridge.kernel_reject`, `R13Bridge.r13_principal_submatrix_rank_le` — **PROVED (classical)** | Exact; active strictly at `st.f7.rank >= 12` (never rank 11). |
| **R2-3** | Backtracking `(U)/(S)` bounds (`Bx/Ax`, `asg`), `x`-line L3 & completed-line `(Ue)/(So)` | `Gen<7>::rec` 3309–3358 (init 3568–3602) | `Z2KNonEmptyReduction.pair_bounds_US`, `Z2R00CombCuts.{S_bound,l3_x,sys_Ue,sys_So,line_card}` — **PROVED (choice-free)** | Exact. |
| **R3-1** | Combinatorial lookahead L3, L4, L5 | `l345_extend<7>` 4138–4224 | `Z2R00CombCuts.{l3_x,l3_w,l4_x,l4_w,unpl_identity,l5_xw,l5_ww,l5_pairSupply}` — **PROVED (choice-free)** | Exact. |
| **R3-2** | Quotient & line-completion laws (`no_c4`, `arc_partner`, `a1_star_cross`, `a3`, `arc`, `b1`, `odd`, `bu3`) | `laws_extend<7>` 3024–3227 | `Z2D1Reduction.hier_consequences_of_min`, `Z2SingleArc.{arc_partner,arc_disjoint}`, `Z2BaseAB.{a1_star_cross,b1_not_five}`, `R00CVQuotient.{a3_quot,line_cycle_even,no_odd_line_cycle}`, `Z2BlockUnion3.no_block_union3_sys` — **PROVED (choice-free)** | Exact (`bu3` checks all placed $w \notin \text{inside}$, strictly weaker than `no_block_union3_sys`, hence sound). |
| **R3-3** | Incremental $\mathbb{F}_7$ R13 + rank-13 QR mod 7 | `extend_f7_copy_ok` 2967–2976 → `f7_extend` 1754–1850 | `R13Bridge.r13_principal_submatrix_rank_le`, `R13Downstream.r13_leg_pivot_qr7`, `R00CVArith.{det_border,det_border1,det_border2_isotropic}`, `R00CVSchurBridge.{r11_border_reject,r12_border_reject_nonsq,kernel_reject,r13_schur_nonzero_reject}` — **PROVED (classical)** | Exact (+0, +1, and isotropic +2 Schur updates). |
| **R3-4** | Per-child 7-adic `Leg49`, `Rank2_49`, `Val7_Odd` | `mod49_343_row` 3617–3644 → `check_mod49_343_candidate` 2076–2171 | `R00CVArith.{newton_ring,newton_step_reduced,right_inv_of_left_inv_mod}`, `R00CVSchurBridge.code_{leg49,rank2_49}_r{12,13}`, `code_val7_{diag,pair}_r13` — **PROVED (classical)** | Exact; `Val7_Odd` strictly off at $r = 12$; divisibility guards checked before reduction. |
| **R3-5** | CD08 PSD + rank caps (`sQ, sS ≤ 15`; `rS, rQ ≤ 20`) | `cd08_row` 3647–3734 → `decide_iv` / `parent_factor` / `psd_weak` | `Z2CD08.no_sys_of_{psd,rank}_{sS,sQ,rS,rQ}` — **PROVED (choice-free)**; `R00CVCert.quad_border_{adj,ker}_neg`, `R00CVQuadIndex.no_sys_of_{dx,ker,det}_{sS,sQ,rS,rQ}` — **PROVED (classical)** | Exact kernel check + outward-rounded interval + exact Bareiss fallback. |
| **R3-6** | `Corank0_Sq`, `MsSExactSquare`, `W15` Hasse corank 0 & 1 | `v3_exact_row<7>` 3783–3841 → `xpiv_build`, `border_minor`, `corank0_sq_ok`, `w15_parent`, `w15_child` | `Corank0SqBridge.{corank0_sq_M_{sQ,sS,rS,rQ},prime_to_lam_part_is_sq,border1_det}`, `MsSExactSquare.msS_minor_isSquare`, `HilbertReciprocityW15.pivot{15,14}_leadingMinors_hasse`, `MsSHasseW15Bridge.pivot{15,14}_hasW15Data` — **PROVED (classical)** | Exact; corank-2 (rank 13) `W15` absent. |
| **R4-1** | `Sylvester2_Mate` direct carried-row lookahead (`sQ`, `sS`) | `sylv_filter<7>` 4442–4742 → `sylv_pair_ok`, `adj_i128`, `dotA` | `Z2R00CombCuts`, `Z2KNonEmptyReduction.pair_bounds_US`, `Z2D1Reduction` — **PROVED (choice-free)**; `Corank0SqBridge.{sylvester_border2_submatrix,sylvester2_mate_M_{sQ,sS}}`, `MsSExactSquare.sylvester2_mate_M_sS_exact_sq`, `HilbertReciprocityW15.pivot15_leadingMinors_hasse`, `R00CVQuadIndex.no_sys_of_{dx,det}_{sQ,sS}` — **PROVED (classical)** | Exact; `kSylvDefault = 2048 \| (1 << 19)` relaxes `US_xw`/`US_yw` at `qxy = 1` (pure relaxation, sound). |

### 4.3 Completeness of Row Enumeration (`hch` (E)) and Scope Boundary

- **Audited written proofs:** `trackC_crit3/PROOFS.md` §6 (Bareiss invariants) and §9(E) (`enumerate_rows_r4` completeness) plus `audit_e1_v3_criteria/REPORT.md` §2.2 (for `engine1_d1_v3`).
- **Empirical differential audit `hchE` (`trackC_crit3/REPORT.md` Track C2 §1, status **EXPLORED**):** Unchanged `engine2_d1_v5b.cpp` compiled against an independent brute-force row enumerator (`hchE/bf.hpp`) across 6 blocks spanning all 3 strata (`b_0000`, `b_0952`, `b_1236`, `b_1678`, `b_2484`, `b_2775`):
  - **`456` states**, **`12,816` pairs**, `19,811,487` engine rows vs. `8,251,936` brute-force rows across **`146,994,393` brute-force leaves**, **`miss = 0`**, `miss_survive = 0`, `eng_dups = 0`, `geo_bad = 0` (every extra engine row is an unpruned `r13` candidate deferred to `r13_border_fast`).
  - Fault-injection negative control (`--weaken-l3` on `b_0000`, 4 states / 117 pairs / `1,844,343` leaves) immediately detected **`103,503` misses**.
- **Scope boundary (explicit caveat, mirroring Note 77 §2.1 & §5):** Lean proves every mathematical pruning rule and the abstract `reduceBy` covering theorem (`hcov`). The bridge from C++ source code, file parsers, Bareiss elimination loops, and `hch` composition to the Lean definitions rests on audited written proofs, code review, and differential/oracle testing — not machine extraction from Lean.

### 4.4 Independent Regeneration of the 2,848-Block Catalog

Two zero-shared-code programs independently enumerated all line-0 `r00` blocks from the `QuotientSystem` definition:
- **Enumerator 1 (Note 80 §4):** `scratch/r00_engine_20261129/phase7_d1_engine/code/regen_r00_cleanroom.cpp` (`7c8aad5e66719915ba62022673c80e92630318a546ac14f5d518fe7f980e584b`, `0` FP ops, `0` 256-bit fallbacks).
- **Enumerator 2 (`trackB_crit3/REPORT.md` §3):** `scratch/r00_wave7_20261205/trackB_crit3/enum/orbits.cpp` + `filter_compare.py` (DFS over all 2-regular loopless multigraphs on 12 orbits, visited-bitmap orbit peeling under the 46,080-element group, exact integer Faddeev–LeVerrier CD08).

| Stage / Metric | Enumerator 1 (Note 80 §4) | Enumerator 2 (`trackB_crit3` §3) | Match |
|---|---:|---:|---|
| Labelled even-cycle $Q$ graphs (matches inclusion-exclusion closed form) | `42,903,835` | `42,903,835` (direct & orbit sum) | **Exact** |
| Canonical even-cycle $Q$ classes (out of `2,083` / `57,318,195` total) | `1,464` | `1,464` (`2,083 - 619`) | **Exact** |
| Valid $(Q, S)$ classes / labelled count before `bu3` | `2,903` / `97,742,440` | `2,903` / `97,742,440` | **Exact** |
| Strata before `bu3` (`star` / `single_arc` / `kneser0`) | `1,116 / 1,203 / 584` | `1,116 / 1,203 / 584` | **Exact** |
| Killed by `bu3` (classes / labelled) | `55` / `309,760` | `55` / `309,760` | **Exact** |
| **Surviving catalog (classes / labelled)** | **`2,848` / `97,432,680`** | **`2,848` / `97,432,680`** | **Exact** |
| **Catalog strata (`star` / `single_arc` / `kneser0`)** | **`1,089 / 1,178 / 581`** | **`1,089 / 1,178 / 581`** | **Exact** |
| Canonical set difference vs. `r00_all_2848.txt` (`65191a59...7b68a`) | `0` and `0` | `0` and `0` | **Exact** |
| `r00_all_2848_meta.tsv` (`8892a46f...79c277`) bid / stratum / tier-`no_c4` diffs | `0 / 0 / 0` | `0 / 0 / 0` (`2,848` rows) | **Exact** |
| Per-block files `r00_blocks_2848/b_0000.txt..b_2847.txt` vs. `r00_all_2848.txt` | — | `2,848/2,848`, `0` mismatches (`audit_e1_v3_criteria` §2.3) | **Exact** |

*(Caveat noted in `trackB_crit3/REPORT.md` §3: both enumerators share the transcribed specification from `QuotientSystem` / Note 80 §4, with zero shared code or algorithm.)*

---

## 5. Criterion 4 — Positive and Negative Controls (All Active Rules)

Because `r00` has no known positive full completion at $m = 7$ (natural $m = 7$ partial frames have $\le 14$ orbits), active rules without a natural $m = 7$ positive instance (`Val7_Odd` at rank 13, `MsSExactSquare` at rank 15, `W15` Hasse at ranks 14/15) are covered jointly by their formal Lean proofs (§4.1), verified partial/synthetic positives, and independent GMP/Python oracles, satisfying `AGENTS.md` §2 Criterion 4.

### 5.1 Engine 1 (`engine1_d1_v3.cpp`) — Standalone External Harness (`scratch/r00_wave7_20261205/controls_e1_v3/`)

Built with **zero edits to `engine1_d1_v3.cpp`** (`fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c` verified unchanged before and after; `0` warnings under `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp`; `sha256_manifest.txt` `43/43` OK on disk). Closes all three Criterion 4 blockers (`C4-1`, `C4-2`, `C4-3`) identified in `audit_e1_v3_criteria/REPORT.md` §3.

| Harness Mode | Assertions PASS | FAIL | Independent Oracle Checks | `ORACLE_FAILS` | Native == Instrumented Stdout SHA-256 |
|---|---:|---:|---:|---:|---|
| `replay` (35/35 frames, 896 steps, 7 roots across all 4 `(tier, no_c4)` cases) | `4,769` | `0` | `0` *(+`40,536` `--self-audit`)* | `0` | `915f3ef6...51f0688` (match) |
| `neg_comb` (`enumerate_rows<7>`, `l345_extend<7>`, `laws_extend<7>`, `mod49_343_row<7>`, `cd08_row<7>`) | `200` | `0` | `107,887` | `0` | `0241afc4...3865fe1` (match) |
| `v3_exact` (`border_minor_i128/_mpz`, `corank0_sq_ok` `exact=false/true`, `v3_exact_row<7>`) | `214` | `0` | `6,926` | `0` | `cc47ffd7...960fea4` (match) |
| `sylv` (`adj_i128`, `dotA`, `sylv_pair_ok`, `sylv_filter<7>`) | `120` | `0` | `333` | `0` | `3efd3dd3...e17be4d` (match) |
| **Total** | **`5,303`** | **`0`** | **`115,146`** | **`0`** | **`4/4` byte-identical** |

- **Key direct-function verifications (`controls_e1_v3/REPORT.md` §3):**
  - Inline F7 RREF (`15` rank-12 + `104` rank-13 states, `111,518` unpruned rows vs. `extend_f7_copy_ok`: `0` oracle fails); all 6 exit branches of `l345_extend<7>` (`100.00%` line coverage); all 10 active checks of `laws_extend<7>`; `check_mod49_343_candidate` direct controls at $r = 12, 13$ (incl. `val7_rk12_v7_2_must_pass`) + `20,365` differential calls on `mod49_343_row<7>` (`0` fails); `cd08_row<7>` (`2,568` accepts, `9,599` rejects vs. GMP Bareiss: `0` fails).
  - `border_minor_i128` vs. `border_minor_mpz` (`40/40` + forced `xp.big = true` + organic `__int128` overflow $D_{10} \approx 10^{50} > 2^{125}$); `corank0_sq_ok` `exact = false` (`32` positives, `36` negatives across all 4 `LAM ∈ {14, 28, 21, 105}`, incl. >64-bit GMP) and `exact = true` (`6` pos, `8` neg); `v3_exact_row<7>` (`6,744` live calls + all 9 Gate 0 rank-14/15 classes); `adj_i128`/`dotA` (`39` PD blocks) and `sylv_pair_ok`/`sylv_filter<7>` (`72` real states under both `2048 | (1<<19)` and `2048` + fault injections).
- **15/15 CLI black-box ablations & `--self-audit` (`controls_e1_v3/REPORT.md` §4):** Executed unchanged `trackA_e1_v3/build/engine1_d1_v3` across all 3 strata (`b_0544` `star`, `b_1089` `single_arc`, `b_2267` `kneser0`) under 5 variants each (`baseline`, `--self-audit`, `--corank0-off`, `--sylv-mask 2048`, `--mate-sylv-off`): **`15/15` `EXIT 0`, `SELFTEST ok`, `survivors = 0`, `unfactored = 0`, `uncertified_float_rejects 0`**, with bit-for-bit identical `R`-lines under `SELF_AUDIT 1` on `3/3` blocks and exact `D0, D1, D2` (and `D4` where applicable) preservation.
- **LLVM source-based coverage (`engine1_d1_v3.cpp`, `5,618` instrumented lines, `controls_e1_v3/REPORT.md` §5):**
  - Controls only: **`69.22%` lines**, `65.17%` regions, `71.36%` functions (`142/199`).
  - Controls + `dfs_smoke` (`b_1089`, `b_2267`): **`83.54%` lines**, `77.35%` regions, `86.43%` functions (`172/199`), with **`90%–100%` line coverage** across all previously-uncovered active search functions (`Gen<7>::rec` `100%`, `l345_extend<7>` `100%`, `laws_extend<7>` `96.84%`, `enumerate_rows<7>` `96.63%`, `check_mod49_343_candidate` `100%`, `mod49_343_row<7>` `100%`, `cd08_row<7>` `100%`, `v3_exact_row<7>` `100%`, `border_minor*` `100%`, `corank0_sq_ok` `100%`, `adj_i128` `100%`, `dotA` `100%`, `sylv_pair_ok` `90.00%`, `sylv_filter<7>` `96.55%`, `compute_hier`/`compute_stab_r0`/`reduce_by` `100%`). Remaining uncovered lines are verified via `llvm-cov show` to be unreachable `die()` overflow guards, `g_dbg` print blocks, disabled non-Run-1 flags, and deep `d >= 10` line-completion branches in `sylv_filter<7>`.

### 5.2 Engine 2 (`engine2_d1_v5b.cpp`) — Track B2 Controls, Ablation & Coverage (`trackB_crit3/REPORT.md` §7)

All Engine 2 figures below are drawn strictly from `scratch/r00_wave7_20261205/trackB_crit3/REPORT.md` §7 (and `HANDOFF_20261207_1300.md` §3 for the manifest count, without opening `trackB_crit3/controls/`):

- **Suite execution & determinism:** Unchanged `engine2_d1_v5b.cpp` (`82d28914...61f49`), all 9 native harness modes (`hier`, `enum`, `laws`, `walk 2000`, `mate 3000`, `mate2`, `syn`, `sym`, `dfs 1089 2267 544`), all 5 Python oracle/rank checks, and all 9 LLVM-instrumented coverage modes exited `rc=0` (`ALLDONE`); `6/6` dumped case files byte-identical native vs. instrumented; exact `R`-line parity with standalone binary on `1089`, `2267`, `544`.
- **Rule coverage:** All `25` active Run 2 rules (rows `1–14`, `16–26` of `trackB_crit3/REPORT.md` §1; row `15` `inline-zker` is OFF) exercised with both positive and negative controls on the real search functions (including `bu3`: `2,848` blocks / `34,176` completions `all_accepted=1` vs. `55` killed blocks / `660` completions `real_rejected=660`; `reduce_by`: `924` nodes, `429,887 → 411,692`, `uncovered_children=0`, `77` bad-group fault injections; `carry-mate`: `167/167` exact match, `615` mutated rows `0` accepted).
- **Oracle audit nuance (`trackB_crit3/REPORT.md` §7.3):** `oracle_walk.log`, `oracle_mate.log`, and `oracle_mate2.log` each report **`ORACLE_FAILS 0`**. `oracle_syn.log` reports **`ORACLE_FAILS 2`** on `2` of `15` synthetic `W15 pair_r15_acc` lines (`DISAGREE:odd+odd 2`), confirmed in `oracle_syn_pair_disagreements.log` to be non-realizable arbitrary minor sequences `(D1..D15)` violating Jacobi's identity (`p | D13` with `p ∤ D12, D14` forces `-D12 * D14` to be a square mod `p`). Thus **`ORACLE_FAILS 0` holds on all genuine/real-matrix cases**, with zero engine defects.
- **Black-box ablation (`trackB_crit3/REPORT.md` §7.4):** `6` blocks (`1089`, `2267`, `0544`, `0000`, `0952`, `2484`) tested across `default`, `--no-carry-mate` (`6/6` bit-for-bit identical `R`-lines), and `--mate-sylv-off` (`6/6` `survivors = 0`, exact `D0, D1, D2, D4` match).
- **LLVM coverage (`trackB_crit3/REPORT.md` §7.5):** `70.21%` regions / `67.62%` branches (controls only); `73.09%` regions / `70.71%` branches (+DFS), with unexecuted regions corresponding to disabled flags (`--inline-zker`, `--no-w15-corank2`), standalone oracle, and wide-integer overflow fallbacks.
- **Manifest status:** `HANDOFF_20261207_1300.md` §3 records `86/86` manifest OK for Engine 2 (`trackB_crit3/sha256_manifest.txt` has `38` entries on disk; `trackB_crit3/controls/sha256_manifest.txt` was not opened under the clean-room boundary and will be re-verified when archiving `proofs/z2_r00_cv/`).

---

## 6. Criterion 5 — On-Disk Reproducibility and Manifests (MET on 2026-12-10)

### 6.1 Pre-Closure Local Manifests Verified on Disk

| Local Manifest | Entries Verified | Result |
|---|---:|---|
| `scratch/r00_wave7_20261205/trackA_e1_v3/sha256_manifest.txt` | `109 / 109` | **OK** (`shasum -a 256 -c`, re-run 2026-12-09) |
| `scratch/r00_wave7_20261205/controls_e1_v3/sha256_manifest.txt` | `43 / 43` | **OK** (`shasum -a 256 -c`, re-run 2026-12-09) |
| `scratch/r00_wave7_20261205/trackC_crit3/sha256_manifest.txt` | `38 / 38` non-engine2 (`39` total) | **OK** (`engine2_d1_v5b.cpp` line skipped under clean-room boundary) |
| `scratch/r00_wave7_20261205/deploy_run1_kit/sha256_manifest.txt` | `6 / 6` | **OK** (`test_kit.py`: `24/24` pytest passing per `deploy_run1_kit/README.md`) |

### 6.2 Final Criterion 5 Archive Bundle (`proofs/z2_r00_cv/`): BUILT 2026-12-10

**2026-12-10 (coordinator, user-authorized):** the coordinator ran `build_z2_r00_cv_bundle.py --output-dir proofs/z2_r00_cv --omarchy-stage-dir scratch/r00_wave7_20261205/closure_stage_20261209/omarchy_stage`. Result: rc 0, `BUNDLE_STATUS PASS`, `local_verified=36/36 (pinned_sha256_matched=34) remote_staged=15/15 errors=0`; `sources/engine2_d1_v5b.cpp` matched its pin `82d289145b705a4b…`. The script hashed the Engine 2 source; no agent opened it. The coordinator then added `build_and_fp/fp_audit_closure_20261209/`, `stage3/stage3_20261209/` (with the comparator controls), `stage3/stage3_audit_20261209/`, `lean_sources/` (`Conway/Z2R00Hook.lean`, `ConwayLattice/R00GrandHook.lean`, `ConwayLattice/HilbertReciprocityW15Corank2.lean`) and this note. It kept the builder's manifest as `SHA256SUMS_builder.txt`, regenerated the master `SHA256SUMS.txt` over every file, and verified it with `shasum -a 256 -c` (rc 0).

History (2026-12-09): the bundle was **not** built in the 2026-12-09 pass. The blocker is mechanical and has nothing to do with the mathematics:

- `scratch/r00_wave7_20261205/closure_kit/build_z2_r00_cv_bundle.py` (its tests pass, `4/4`) lists `scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b.cpp` → `sources/engine2_d1_v5b.cpp` among its local artifacts and hashes it even in `--dry-run`. The closure agent works under a clean-room rule that forbids reading or touching anything under `omarchy_deploy/` or any `engine2*` source. Running the builder as written would break that rule. Dropping the Engine 2 source from the bundle would break Criterion 5 ("archived source code"). Neither was done.
- The builder also has no entries yet for: the 2026-12-09 FP disassembly audits (`logs/fp_audit_closure_20261209T124005Z/`), the Stage 3 kernel audit (`~/conway_kit/stage3_audit_20261209/`, §7), the comparator self-test and controls (`~/conway_kit/stage3_20261209/`), and the three untracked Lean files.

**What is ready:**
- All `14` remote artifacts the builder expects, plus the closure report, are staged byte-for-byte under `scratch/r00_wave7_20261205/closure_stage_20261209/omarchy_stage/`. This directory works as `--omarchy-stage-dir`. It includes `logs/full_2848_cross_pool_audit.txt`, a byte-identical copy of `logs/full_2848_closure_audit_20261209T123050Z.txt` created on omarchy for the builder's expected name.
- Snapshots: `runs/run1_e1v3_d1/RUN1_V3_SNAPSHOT.sha256` (`2,387` entries, SHA-256 `e5eec84f3ddc1a33f212258e4c62131b21f2eed13e017a6dc66433f742163e4d`), `RUN2_SNAPSHOT.sha256` (`2,849` verified), `SNAPSHOT_20261205.sha256` (`646` verified).
- FP audit directory: `12` files, own `SHA256SUMS.txt`, `12/12` OK locally.

**To close Criterion 5** (for an agent outside the Engine 1 clean room, or the coordinator): run `build_z2_r00_cv_bundle.py --output-dir proofs/z2_r00_cv --omarchy-stage-dir scratch/r00_wave7_20261205/closure_stage_20261209/omarchy_stage`. Then add the FP audit, Stage 3 and comparator-control directories plus the three untracked Lean files, regenerate `SHA256SUMS.txt`, and verify it with `shasum -a 256 -c` (rc 0). Done on 2026-12-10 (see the top of §6.2).

## 7. Independent Lean Kernel Audit (Stage 3: `comparator + nanoda + landrun`), 2026-12-09

**Tree audited:** `~/conway_kit/conway99_stage3` on omarchy is a `git archive` of `4b22ff8` (`Conway/`, `ConwayLattice/` sources, lakefiles, manifests, toolchains) plus the three untracked files. Their SHA-256 values were checked with `sha256sum -c` before and after the build:
- `Conway/Z2R00Hook.lean` `8417095e…1fced6a`
- `ConwayLattice/ConwayLattice/R00GrandHook.lean` `ea1d93cc…c863f13dcc422`
- `ConwayLattice/ConwayLattice/HilbertReciprocityW15Corank2.lean` `ac9982c3…aef4b29a6a`

The Mac-local modification of `Conway/Z84Symmetry.lean` is **not** in this tree.

**Toolchain and tools (omarchy, built from source without sudo):**
- Lean `4.33.1` (elan), Mathlib from cache.
- `lean4export` `15f6055e299ad5b89345e533cc2192f4cc00f659` and `comparator` `3927ad383f208ae977c340a91c48ac9b497d2097`, both with toolchain pinned to `v4.33.1`.
- `nanoda_lib` `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (rustc `1.100.1`).
- `landrun` `573aa723afb16bb1da2dbe24fc00df46cd0ad13b` (v0.2.0, go `1.27.5`).

**Builds:** 43 targets, one `lake build` per target, `nice -n 10`, all rc `0`. The log `~/conway_kit/stage3_20261209/logs/build_status.tsv` covers 12:38–13:47 UTC. Peak system memory was `18,780` MB and swap use `0`. The three untracked files emit `0` warnings and `0` `sorry`.

**Tool controls:**
- `comparator` upstream test suite (`lean --run runtests.lean` with real landrun): `14/14` PASS.
- Six local controls with `enable_nanoda: true` (`~/conway_kit/stage3_20261209/controls/RESULTS.txt`) all behave as expected:
  - P1 `decide` over `Nat` with the choice-free allowlist: rc `0`, nanoda and Lean both accept.
  - P2 `Classical.em` with the classical allowlist: rc `0`, both accept.
  - N1 `Classical.em` with the choice-free allowlist: rc `1`, "Illegal axiom detected: 'Classical.choice'".
  - N2 project axiom: rc `1`.
  - N3 statement mismatch: rc `1`.
  - N4 `sorry`: rc `1`, `sorryAx`.

**Driver:** `scratch/r00_wave7_20261205/stage3_kernel_kit/stage3_driver.py` (SHA-256 `7726a775…bf69a4ae`) replaces `run_stage3_check.sh` for this run. That script was not used, for four reasons:
- Its nanoda config had no `permitted_axioms` or `nat_extension`.
- Its target list omitted `HilbertReciprocityW15Corank2`.
- It used a key (`external_kernels`) that comparator `3927ad38` does not know.
- It ran under `set -e`.

For each module the driver does two things:
1. It runs `lake env lean <file>` and parses every `#print axioms` line.
2. For each axiom group it runs comparator with the tight allowlist: `[propext, Quot.sound]` for choice-free, `[propext, Classical.choice, Quot.sound]` for classical. Comparator builds in landrun, exports with lean4export, checks the allowlist, runs `nanoda_bin`, and replays into the Lean kernel.

Command:
`python3 -I -B stage3_driver.py --repo ~/conway_kit/conway99_stage3 --out ~/conway_kit/stage3_audit_20261209 --tools ~/conway_kit/stage3_tools`

**Scope caveat:** challenge and solution are the same module, so comparator's statement-match check is vacuous here. The run establishes four things:
- the build inside the sandbox succeeds;
- the exact axiom sets hold, enforced as allowlists;
- an independent kernel (nanoda, Rust) accepts the exported proofs;
- a second Lean-kernel replay of the export accepts them.

It does not validate that the Lean statements say what the prose claims.

| Module | `#print axioms` decls | Exact axiom sets (from `lake env lean`) | Comparator groups (nanoda + Lean replay) | Wall (s) |
|---|---:|---|---|---:|
| `Conway.R00CVQuotient` | 7 | 6 × `[propext, Quot.sound]`, 1 × none | choice-free: PASS | 2.9 |
| `Conway.R00CVReduce` | 14 | 8 × `[propext, Quot.sound]`, 4 × `[propext]`, 1 × `[Quot.sound]`, 1 × none | choice-free: PASS | 1.4 |
| `Conway.Z2KNonEmptyHook` | 4 | 4 × `[propext, Quot.sound]` | choice-free: PASS | 363.0 |
| `Conway.Z2R00Hook` (untracked) | 7 | 7 × `[propext, Quot.sound]` | choice-free: PASS | 246.7 |
| `ConwayLattice.R00CVArith` | 17 | 2 × `[propext, Quot.sound]`, 1 × `[propext]`, 14 × classical | choice-free (3): PASS; classical (14): PASS | 5.1 / 16.7 |
| `ConwayLattice.R00CVCert` | 6 | 6 × classical | classical: PASS | 11.5 |
| `ConwayLattice.R00CVQuadIndex` | 19 | 19 × classical | classical: PASS | 20.5 |
| `ConwayLattice.R00CVSchurBridge` | 23 | 23 × classical | classical: PASS | 143.3 |
| `ConwayLattice.HilbertReciprocityW15Corank2` (untracked) | 20 | 20 × classical | classical: PASS | 184.6 |
| `ConwayLattice.GrandClassificationOrder11` | 3 | `no_rowZeroSorted`, `conway_literature_bounds_kernel`: `[propext, Quot.sound]`; `conway_aut_trivial_of_hZ2`: classical | choice-free (2): PASS (closure includes the 8,809-module `Z11Kernel` certificate); classical (1): PASS | 3,037.8 / 13,001.4 |
| `ConwayLattice.R00GrandHook` (untracked) | 6 | 3 × `[propext, Quot.sound]` (`noInvolutionOneFixed_of_*`), 3 × classical (`conway_aut_trivial_of_*`) | choice-free (3): PASS; classical (3): PASS | 252.9 / 13,320.5 |

"Classical" means `[propext, Classical.choice, Quot.sound]`. No `sorryAx` and no non-standard axiom appears in any output.

**Hook theorems (all implications; none proves `NoKEdge`, `NoR00`, `NoR00Line0Min`, `hZ2` or $\mathrm{Aut}(G) = \{1\}$):**
- `Matrix99.Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min : NoKEdge → NoR00Line0Min → NoInvolutionOneFixed`: **PROVED (choice-free)**, `[propext, Quot.sound]`. The same holds for `noInvolution_of_noKEdge_noR00`, `noInvolution_of_cases9_noR00Line0Min`, `noR00_of_noR00Line0Min`, `noKE_of_noR00`, `ke_imp_kEmptyQ` and `mate_eq_mt`.
- `Matrix99.noInvolutionOneFixed_of_{noKEdge_noR00, noKEdge_noR00Line0Min, cases9_noR00Line0Min}`: **PROVED (choice-free)**, `[propext, Quot.sound]`.
- `Matrix99.conway_aut_trivial_of_{noKEdge_noR00, noKEdge_noR00Line0Min, cases9_noR00Line0Min}`: **PROVED (classical)**, `[propext, Classical.choice, Quot.sound]`.
- `NoR00Line0Min` is the statement whose truth the 2,848-block search claims: no `QuotientSystem Q S` with `KEmptyQ Q` whose line 0 has minimal `lineTier`. It is a Lean `Prop`, **not** a theorem. Its status is that of `r00`, EXPLORED.

**Result:** `STAGE3_STATUS PASS`, driver rc `0`, finished 2026-12-10 01:57 UTC. `11` modules, `126` declarations, `17` comparator groups, each with `Nanoda kernel accepts the solution`, `Lean default kernel accepts the solution` and `Your solution is okay!`.

Logs and manifest: `~/conway_kit/stage3_audit_20261209/` (`summary.tsv`, `axioms.tsv`, `logs/`, `configs/`, `sha256_manifest.txt` with `41` entries, `41/41` OK on omarchy and again after copying to the Mac). A local copy is at `scratch/r00_wave7_20261205/closure_stage_20261209/stage3_audit_20261209/`, and the build/control logs are at `closure_stage_20261209/stage3_20261209/` (own `SHA256SUMS.txt`, without `.lake`). They are not yet in `proofs/z2_r00_cv/` (§6.2).

## 8. Remaining Open Questions

1. **Closing `r00` as `COMPUTATIONALLY VERIFIED`:** the only open item is Criterion 5. Build `proofs/z2_r00_cv/` with the Engine 2 source (outside the Engine 1 clean room), add the FP and Stage 3 audit directories and the three untracked Lean files, verify the master `SHA256SUMS.txt`, commit the untracked Lean files, and only then promote this note to `docs/hz2_paths/85_r00_computational_verification.md`. Separately, unload the Mac launchd agent that keeps writing into `run1_e1_d1/blocks/` (§3.3).
2. **Upgrading `NoKEdge` ($K \ne \emptyset$) and `r00` ($K = \emptyset$) from `COMPUTATIONALLY VERIFIED` to formal `PROVED` (Lean/DRAT):**
   - For `NoKEdge` (Note 77 §7a): kernel-checking the 259,111-block catalog enumerator, the 220,125 Farkas refutations, and the 19,216 Stage 2 trees ($\approx 2.4 \times 10^8$ nodes).
   - For `r00`: either (a) kernel-checking the 2,848-block line-0 catalog enumerator (`42,903,835` even-cycle $Q$ graphs) together with a verified certificate checker replaying the $\approx 4.9 \times 10^8$ search-tree refutations (PSD/rank, 7-adic, square-minor, and `W15` Hasse witnesses), or (b) producing `drat-trim`-verified UNSAT certificates for the 12 `K = ∅` subcase CNFs (`Z2KNonEmptyHook.noInvolution_of_noKEdge_cnfKE`). Until both `NoKEdge` and `r00` are formally certified, `hZ2` and $\mathrm{Aut}(G) = \{1\}$ remain **COMPUTATIONALLY VERIFIED**, not formal **PROVED**.
3. **The $3K_2$ partner 3-cycle conjecture:** Remains **PENDING** (earlier zero-survivor claims retracted in Note 82 §6).
4. **Existence of Conway's 99-graph (`srg(99, 14, 1, 2)`):** Remains **OPEN / PENDING**. Excluding all nontrivial automorphisms leaves the rigid case ($\mathrm{Aut}(G) = \{1\}$) untouched, which is the prevailing expectation in the literature if the graph exists.
