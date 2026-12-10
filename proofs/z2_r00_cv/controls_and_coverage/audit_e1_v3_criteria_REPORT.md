# Forensic Criterion 1 / 3 / 4 Audit of `engine1_d1_v3.cpp` (Wave 7, Point 2)

- **Target source:** `scratch/r00_wave7_20261205/trackA_e1_v3/engine1_d1_v3.cpp` (6,058 lines)
- **Target SHA-256:** `fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c` (verified on disk)
- **Local macOS ARM64 binary:** `scratch/r00_wave7_20261205/trackA_e1_v3/build/engine1_d1_v3` (`8ba0e56957a4426444f9d6835a45785bf65b5a7dc6cd23841b6fa357bea3a04d`, built with `0` warnings under `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp`)
- **Target Run 1 invocation:**
  `engine1_d1_v3 --mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2 <block.txt>`
- **Clean-room boundary (Criterion 2):** No `engine2*` source file, binary, wrapper, or excluded wave 5/6 directory was opened, grepped, or inspected. `trackB_crit3/REPORT.md` was read **only** in §3 (lines 138–174, independent catalog enumeration). All findings below come from direct line-by-line inspection of `engine1_d1_v3.cpp`, the Lean modules on disk, `trackC_crit3/PROOFS.md`, and `trackA_e1_v3` logs/controls.
- **Status of `r00` / `hZ2` / Run 1:** **PENDING** / **EXPLORED**. This audit does not prove any mathematical theorem and does not promote Run 1 to **COMPUTATIONALLY VERIFIED**.

---

## 0. Executive Verdict

| Question | Verdict | Summary |
|---|---|---|
| **Deploy unchanged `engine1_d1_v3.cpp` to Run 1 on `omarchy`?** | **CONDITIONAL-GO** | **Zero mathematical soundness bugs, zero unproven active cuts, zero silent integer overflows, and zero C++-to-Lean guard discrepancies** were found in `engine1_d1_v3.cpp`. No source edits to `engine1_d1_v3.cpp` are required before running CPU on `omarchy`, provided the Linux build/run checklist in §5 is followed (explicit CLI flags, `-fno-fast-math -ffp-contract=off -frounding-math`, verified `SELFTEST ok`, and an x86_64 `objdump` FP audit). |
| **Does `engine1_d1_v3` ALREADY satisfy Criteria 1, 3, and 4 of `AGENTS.md` §2 for `COMPUTATIONALLY VERIFIED`?** | **NO (Criterion 4 BLOCKER)** | **Criterion 1:** MET (with 7 documented advisories, none unsound). **Criterion 3:** MET (all 15 active rule groups map cleanly to PROVED Lean theorems + audited code correspondence here; 2,848-block catalog independently regenerated and verified 0/2,848 mismatches against `r00_blocks_2848/b_XXXX.txt`). **Criterion 4:** **NOT YET MET** — the existing 80-case `--controls` suite invokes standalone duplicate checkers (`frame_accept`, `frame_v3_ok`, `*_viol`, `raw_mod49_343`) and **never executes** `engine1_d1_v3`'s actual search functions (`v3_exact_row`, `border_minor`, `adj_i128`, `sylv_filter`, `sylv_pair_ok`, `enumerate_rows`, `l345_extend`, `laws_extend`, `mod49_343_row`, `cd08_row`, `reduce_by`), and `corank0_sq_ok(..., false)` has zero negative controls. All Criterion 4 blockers can be closed **without modifying `engine1_d1_v3.cpp`** via a standalone external C++ harness (§4.3). |

---

## 1. Criterion 1 Audit: Rigorous Arithmetic, FP Paths, and Integer Overflow Bounds

### 1.1 Default CLI Flags vs Run 1 Invocation
In `main()` (lines 5993–6023) and globals (lines 2225–2228, 4298–4299):
- **Compiled defaults:** `--mode II`, `--order k3`, `g_msS_exact = 0`, `g_hasse = 0`, `g_mate_sylv = 1`, `g_corank0 = 1`, `g_sylv_mask = kSylvDefault = 2048 | (1 << 19)`.
- **Required Run 1 flags:** `--mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2`. Omitting `--mode D1 --order d1` silently runs Mode II with `k3` order; omitting `--msS-exact-sq --hasse-w15-full` disables `MsSExactSquare` and `W15`.

### 1.2 Floating-Point Execution Audit
**Floating-point arithmetic IS executed during Run 1**, exclusively inside the outward-rounded IEEE-754 interval CD08 fast path (`cd08_row`, lines 3647–3734):
1. `build.sh` compiles with `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math`.
2. Every invocation runs `rounding_self_test()` (lines 239–263), `interval_random_test()` (lines 361–417, 5,000 random ops checked against exact `i128` rationals), and `border_self_test()` (lines 1443–1539, 200 random rank-deficient Gram matrices comparing `decide_iv` and `try_interval_cholesky_pd` against exact Bareiss).
3. `run_search()` sets `require_round(FE_UPWARD, "search")` (line 5631) with `fesetround` + `fegetround` verification and compiler memory barriers (`asm volatile("" ::: "memory")`). Every interval primitive (`iv_point`, `iv_add`, `iv_neg`, `iv_sub`, `iv_mul`, `iv_inv`, `iv_sqrt`, lines 73–175) wraps operations in `barrier()` (inline asm register barrier preventing hoisting/CSE across rounding modes).
4. **Interval soundness verification:**
   - Representation `Iv{nl, hi, ok}` encodes $[-nl, hi]$ under `FE_UPWARD` ($\nabla_\uparrow$).
   - `iv_add`: $\nabla_\uparrow(a.\text{nl}+b.\text{nl}) \ge a.\text{nl}+b.\text{nl}$, $\nabla_\uparrow(a.\text{hi}+b.\text{hi}) \ge a.\text{hi}+b.\text{hi}$. Since every interval constructed from exact integer inputs encloses a finite real $x$, $-nl \le x \le hi \implies nl > -\infty$ and $hi > -\infty$, so $+\infty + (-\infty) = \text{NaN}$ cannot occur.
   - `iv_inv`: rejects $0 \in [lo, hi]$ and `NaN` via `if (!(lo > 0.0 || hi < 0.0)) return {}`. Computes $hi = \nabla_\uparrow(1/lo)$ and $nl = \nabla_\uparrow(-1/hi) = -\nabla_\downarrow(1/hi)$. Sound for both positive and negative intervals (including $hi = +\infty$).
   - `iv_sqrt`: rejects negative $lo$, `NaN`, or $hi < lo$ via `if (!(lo >= 0.0) || !(hi >= lo)) return {}`. For $lo > 0$, uses $\sqrt{lo} \ge lo / \nabla_\uparrow(\sqrt{lo})$ with `neg_quot = barrier((-lo) / s_up)` $= \nabla_\uparrow(-lo / s_{\text{up}}) \ge -\sqrt{lo}$, so `lower = -neg_quot` $\le \sqrt{lo} \le \sqrt{x} \le \nabla_\uparrow(\sqrt{hi})$. Guarded by `if (!(lower <= su)) return {}`.
   - `iv_mul`: evaluates all 4 endpoint products upward (`hi`) and negated products upward (`nl`). Edge case: lacks explicit `std::isfinite` checks; however, if `0 * inf = NaN` hits `p0`, `hi` remains `NaN` (conservative — fails both `< 0.0` and `> 0.0` in `decide_iv` and falls back to exact Bareiss), and if a true product is unbounded above, the nonzero endpoint of the other factor yields $+\infty$ (non-`NaN`) which overrides any finite `hi`.
   - `try_interval_cholesky_pd` (lines 1049–1073): succeeds **only** if every diagonal radicand satisfies `s.lo() > 0.0` and `Lc[i][i].lo() > 0.0`, strictly certifying PD of full rank $n$ ($nf = 0$). Any failure falls back to exact Bareiss (`parent_factor`, lines 1293–1368).
   - `decide_iv` (lines 1373–1441): runs exact `i128` kernel check $K^T c = 0$ first (with `verify_exact_kernel` checking $M k = 0$ on every parent), then outward-rounded forward solve $[L][y] = c_P$ and $[\text{sch}] = \delta - \sum [y_i]^2$. Rejects **only** on `sch.hi < 0.0` (certified non-PSD) or `sch.lo() > 0.0 && r >= rmax` (certified rank $> r_{\max}$); accepts **only** on `sch.lo() > 0.0 && (nf == 0 || ker_exact_ok)`. Any straddling, `NaN`, or `!ok` returns `-1` and falls back to exact integer Bareiss (`border_p` → `psd_weak`).
5. **Disassembly audit (`logs/fp_audit/fp_audit_v3_final.txt`):** All 24 `V3_EXACT` symbols have **0 FP instructions** (`EXACT_PATH_FP_FREE YES`). The 1 flagged instruction in `enumerate_rows<7>` was inspected directly via `otool -tvV` and confirmed to be `fmov d3, d2` followed by `fmov w7, s3` (register bit copy, zero FP arithmetic). All remaining 476 FP instructions are in the 7 inherited v2 interval/self-test/timer functions (`_main`, `decide_iv`, `try_interval_cholesky_pd`, `finish_interval`, `parent_factor`, `iv_div`, `Fact::Fact`).

### 1.3 Complete Arithmetic & Integer Overflow Audit Table (`M = 7`, Run 1)
Exact Gram-Hadamard bounds for `Geo<7>` PSD submatrices ($M = V^T V$ with $\|v_i\|^2 = d$, so every $k \times k$ minor $|\det(V_I^T V_J)| \le d^k$ by Cauchy-Binet + Hadamard):
- `sS` ($p=0$): `diag = 10`, `LAM = 28`, `RMAX = 15`, `COEFF = -4`, `M_entry ∈ [-5, 10]`, `max|M| = 10`.
- `sQ` ($p=1$): `diag = 5`, `LAM = 14`, `RMAX = 15`, `COEFF = -2`, `M_entry ∈ [-5, 5]`, `max|M| = 5`.
- `rS` ($p=2$): `diag = 10`, `LAM = 21`, `RMAX = 20`, `COEFF = 3`, `M_entry ∈ [-4, 10]`, `max|M| = 10`.
- `rQ` ($p=3$): `diag = 50`, `LAM = 105`, `RMAX = 20`, `COEFF = 15`, `M_entry ∈ [-10, 50]` (off-diag `∈ [-10, 26]`), `max|M| = 50`.

| Path / Function (lines) | Integer Type(s) | Exact Upper Bound at `M = 7` | Type Limit | Overflow Guard / Fallback | Silent Overflow Possible? |
|---|---|---|---|---|---|
| `St<7>` state arrays (`Q,S,esum,ssum,rows,dQ,rS,ecount`, 2849–2920) | `int8_t`, `int16_t` | `Q∈[0,2]`, `S∈[-1,1]`, `esum≤4`, `rows≤12`, `|dQ|≤100`, `|rS|≤44`, `ecount≤12` | `±127`, `±32767` | Exact by domain | **No** |
| `Gen<7>::rec` & `l345_extend` (3269–3613, 4138–4224) | `int` (32-bit) | `|rsum| ≤ 42·6 = 252`, `|Bx|,|Ax|,|dq|,|rs| ≤ 200` | `±2.14×10⁹` | Exact by domain | **No** |
| `f7_extend` / `rank_f7` (1754–1876) | `int`, `int8_t` | `r ≤ 13`, `s ≤ 13·6·6 = 468`, reduced mod 7 | `±2.14×10⁹` | Exact by domain | **No** |
| `build_mod49_state` / `check_mod49_343_candidate` (1925–2171) | `int64_t`, `int` | Max sum `|s| ≤ 13·48·342 = 213,408`; `|q| ≤ 144·342 = 49,248` | `±9.22×10¹⁸` | Exact by domain | **No** |
| `verify_exact_kernel` & `decide_iv` kernel dot (1075–1089, 1400–1410) | `i128` | `K_piv, K_diag ≤ 2⁶⁰` (`kKerLim`), `r ≤ 20`, `|c| ≤ 50` ⇒ `|dot| ≤ 21·50·2⁶⁰ < 2⁷¹` | `±2¹²⁷` | `kKerLim = 1LL<<60` checked in `build_exact_kernel*` | **No** |
| `bareiss_i128` / `parent_factor` (810–848, 1293–1368) | `i128` + `U256` → `Big` | PSD minors: `sQ ≤ 2³⁵`, `sS ≤ 2⁵⁰`, `rS ≤ 2⁶⁷`, `rQ ≤ 2¹¹³`; non-PSD 21×21 `rQ` border `≤ 127²¹ ≈ 2¹⁴⁷` | `elim_ff` `≤ 2¹²⁵`; `U256` numerator `≤ 2²⁵⁶` | `elim_ff` → `elim_ff_u256` (checked `< 2¹²⁵`) → `bareiss_big` / `parent_factor_big` (arbitrary-precision `Big`) | **No** |
| `xpiv_build` (2529–2638) | `i128` + `U256` → GMP `mpz_t` | Same PSD minor bounds (`rQ ≤ 2¹¹³ < 2¹²⁵`; `sS ≤ 2⁵⁰`, `sQ ≤ 2³⁵`) | `elim_ff` `≤ 2¹²⁵` | `overflow` triggers full GMP redo (`xp.big = true`, `mpz_tdiv_qr` rem==0 assertion) | **No** |
| `border_minor` (`_i128` / `_mpz`, 2641–2711) | `i128` + `U256` → GMP `mpz_t` | PSD child minor `≤ 2¹¹³`; non-PSD `rQ` border `≤ 2¹⁴⁷` | `elim_ff` `≤ 2¹²⁵` | `!xp.big && border_minor_i128(...)` else `border_minor_mpz` (unbounded GMP, rem==0 assertion) | **No** |
| `corank0_sq_ok` (2715–2731) | GMP `mpz_t` | Unbounded (`mpz_divexact_ui` + `mpz_perfect_square_p`) | Unbounded | Dies if `det ≤ 0` | **No** |
| `d_as_i64` / `w15_parent` / `w15_child` (2742–2802) | `int64_t`, `u64`, `u128` | `M_sS` PSD minors $k \le 15$: $D_k \le 10^{15} \approx 2^{49.83} \ll 2^{62}$ | `2⁶²` (`d_as_i64`) | `d_as_i64` calls `die()` if $v \notin (0, 2^{62}]$; `mulmod64` uses `u128`; `isqrt64` uses `u128` | **No** |
| `hilb` / `legendre_s` / `jacobi64` (2378–2429) | `int64_t`, `u64` | `|a|, |b| ≤ 2⁶²`; `-a` safe; `p ≤ 2⁶²` | `±2⁶³` | `d_as_i64` enforces `≤ 2⁶²` | **No** |
| `adj_i128` in `sylv_filter` (4305–4332, 4478) | `i128` + `U256` | Only called on `sQ` (`r≤15`, `diag=5`) and `sS` (`r≤15`, `diag=10`). Every intermediate Gauss-Jordan entry `≤ 10¹⁵ < 2⁵⁰`; `piv·aij ≤ 10³⁰ < 2¹⁰⁰` | `2¹²⁵` | Checked via `elim_ff`; calls `die("sylv: adjugate overflow")` + `die` if `s.D != s.xp.D[s.r]` | **No** |
| `sylv_filter` `Acy`, `qy`, `Dy`, `dotA`, `Dx` (4347–4361, 4544–4592) | `i128` | For `sS` ($r \le 15$): `|Acy| ≤ 15·10¹⁴·10 < 2⁵⁴`, `|q| ≤ 15·2⁵⁴·10 < 2⁶¹`, `|Dx|,|Dy| < 2⁶²`. For `sQ`: `< 2⁴⁵` | `±2¹²⁵` (`add_i`) | Every mul/add checked via `mul3`/`add_i`; calls `die()` on overflow | **No** |
| `sylv_pair_ok` `qxy`, `B`, `N = Dx·Dy − B²`, `D15 = N / D` (4366–4438) | `i128` → GMP `mpz_t` | `|qxy| < 2⁶¹`, `|B| < 2⁶²`; `N` and `N / D` computed in unbounded **GMP `mpz_t`**; `D15 ≤ 10¹⁵ < 2⁵⁰` | `±2¹²⁵` / unbounded GMP | Checked `mul3`/`add_i` (`die`); exact `mpz_tdiv_qr` rem==0 (`die`); `mpz_get_i128` + `d_as_i64` (`die`) | **No** |
| `sylv_filter` `w_ok`, `ww_ok`, `dq_yx` (4614–4714) | `int` (32-bit) | `|dq|, |rs|, |nes|, |nss| ≤ 200` | `±2.14×10⁹` | Exact by domain | **No** |

*(Empirical check across all 24 `cal24` blocks in `logs/parity_v3_fast/`: `max_bits = 80`, `fb_bigint = 0`, `xpiv_mpz = 0`, `mpz_border = 0`, `unfactored = 0`, `uncertified_float_rejects = 0`.)*

### 1.4 Criterion 1 Forensic Advisories (Non-Blocking for Soundness, Documented for Honesty)
1. **`uncertified_float_rejects 0` is a hardcoded literal (line 5658):** It is not incremented by a counter; its truth rests on the code audit proving no uncertified FP reject exists in `engine1_d1_v3.cpp`.
2. **`w15_parent` `unfactored` counter and guard gap (lines 2758, 2796, 3823, 4426, 4480):**
   - When `factor64(D[k], f)` fails inside `w15_parent` (line 2758), `wp.unfactored = true` is set, **but `g_unfactored` is never incremented** in `v3_exact_row` (line 3823) or `sylv_filter` (line 4480) — only in `w15_child` (line 2792) and `sylv_pair_ok` (line 4421).
   - Furthermore, if `wp.unfactored` were ever `true`, an odd prime $p$ missed in `w15_parent` and later found in `D_{r+1}` (`w15_child` line 2796) or `D14/D15` (`sylv_pair_ok` line 4426) would wrongly assume $\prod_{k=1}^{r-1} (D_k, -D_{k+1})_p = 1$.
   - **Reachability at `M = 7`:** Effectively unreachable. Every parent minor satisfies $D_k \le 10^{14}$, so every composite cofactor $> 1000$ has a prime factor $\le 10^7$ (prime squares are split by `isqrt64` before Pollard rho); `rho_split` runs Floyd cycle-finding without iteration cap across 199 polynomials $c = 1..199$. Observed: `0` unfactored in 186,328,845 `factor64` calls across `cal24` and `0` in 55,737 Gate 0 cases.
3. **`rho_split` addition `(mulmod64(v, v, n) + c) % n` (line 2298):** Safe because `d_as_i64` caps $n \le 2^{62} \ll 2^{64} - 200$.
4. **`mul_i` / `Big::from_i128` unary negation (lines 646, 648, 436):** Safe because every `i128` produced by `mul_i`/`add_i`/`elim_ff_u256` satisfies $|v| \le 2^{126} < 2^{127}$ (`INT128_MIN` is unreachable).
5. **`iv_mul` lacks explicit `std::isfinite` checks (lines 117–137):** Safe because every interval contains a finite exact real and `NaN` fails all comparisons in `decide_iv` / `try_interval_cholesky_pd` / `finish_interval` (falling back to exact Bareiss).
6. **`run_search` rounding-mode exit check (line 5681):** `run_search` asserts `FE_UPWARD` at entry (line 5631) and restores `FE_TONEAREST` at exit (line 5681) without checking `fegetround() == FE_UPWARD` right before restore. Standard libc/GMP calls do not alter FPCR/MXCSR.
7. **Linux FP audit:** `fp_audit.py` parses macOS ARM64 `otool -tvV`. On `omarchy` (x86_64 Linux), run an equivalent `objdump -d` check on the compiled Linux binary and archive it in the Run 1 manifest.

---

## 2. Criterion 3 Audit: Active Rule Inventory, Lean Mapping, and Guard Audit

### 2.1 Note on Code Correspondence
`trackC_crit3/PROOFS.md` (§1–§9) was written for a different codebase (`engine2_d1_v5b`). The table below audits **`engine1_d1_v3.cpp` directly from first principles** against the Lean formalization on disk (`Conway/R00CVQuotient.lean`, `Conway/R00CVReduce.lean`, `ConwayLattice/ConwayLattice/R00CV{Arith,Cert,QuadIndex,SchurBridge}.lean`, plus the existing `Conway/Z2*.lean` and `ConwayLattice/ConwayLattice/*.lean` modules).

### 2.2 Complete Active Rule Table for `engine1_d1_v3` (Run 1 Flags)

| ID | Rule / Mechanism | `engine1_d1_v3.cpp` Function & Lines | Lean Theorem(s) & Taxonomy | Guard-Match & Soundness Audit |
|---|---|---|---|---|
| **R0-1** | Root F7 rank $\le 13$ & rank-13 QR mod 7 | `search_root` 4750–4755 → `attach_f7` 2935–2954 → `f7_extend` 1754–1850 | `R13Bridge.r13_principal_submatrix_rank_le`, `R13Downstream.r13_leg_pivot_qr7`, `R00CVSchurBridge.{no_nonsingular_principal,r13_parent_nonsq_reject}` — **PROVED (classical)** | Exact (`C[0] + (-4)·S = MsSMat`; `is_qr` checks `{1,2,4} mod 7`). Vacuous on 12-orbit line-0 roots (`n=12 ⇒ rank≤12`). |
| **R0-2** | Root 7-adic Leg49, Rank2_49, Val7_Odd | `search_root` 4758–4778 → `build_mod49_state` 1925–2016 → `check_mod49_343_matrix` 2019–2057 | `R00CVArith.{newton_ring,newton_step_reduced,right_inv_of_left_inv_mod}`, `R00CVSchurBridge.{code_leg49_r12,code_rank2_49_r12,code_leg49_r13,code_rank2_49_r13,code_val7_diag_r13,code_val7_pair_r13}` — **PROVED (classical)** (`newton_ring` **choice-free**) | Exact. `Val7_Odd` strictly gated on `ms.has343 && ms.r == 13 && k >= 1` (line 2031). Vacuous on 12-orbit roots (`k=0` at `r=12`). |
| **R0-3** | Canonical line-0 hierarchy tier & `no_c4` | `compute_hier` 2992–3021 (called 4781) | `Z2D1Reduction.{exists_min_lineTier,hier_consequences_of_min,hasStar_iff,hasK1_iff,hasC4_iff}`, `Z2R00CombCuts.exists_line0_min` — **PROVED (choice-free)** | Exact. `has_star ⇒ tier=0, no_c4=false`; `has_k1 ⇒ tier=1, no_c4=false` (never sets `no_c4` on `single_arc`); else `tier=2, no_c4=!has_c4`. Matches `lineTier` ordering. |
| **R1-1** | Line-0 stabilizer `Stab(r0)` | `compute_stab_r0` 4050–4094, `build_sym_elem` 3982–4022 | `Z2R00CombCuts.{SignedSym.act_preserves,stab_filter_agree,mkSym_line0}` — **PROVED (choice-free)** | Exact. Enumerates $S_6 \times \{0,1\}^7$ (covers 46,080-element group twice; harmless since `reduce_by` requires only a nonempty subset of `Stab`). `o12`/`e12` matches `build_sym_elem` on line 0 (`a=0 < b=pi[j]`). |
| **R1-2** | Depth-0 `M0` & Depth-1 `M1` symmetry reduction + `dyn_tri_after` | `search_root` 4816–4894, `reduce_by` 4101–4128, `dyn_tri_after` 3951–3975 | `Z2R00CombCuts.{d0_reduce,d1_reduce,d01_chain}`, `R00CVReduce.{reduceBy_cover,keyEq_of_codeKey,hcov_of_reduceBy,presI_of_inStab}` — **PROVED (choice-free)** | Exact match to `R00CVReduce.reduceBy`: 84-byte key `key[g.o[w]] = q[w]`, `key[42+g.o[w]] = eta[x]·eta[w]·s[w]`, identity always in `M0`/`M1`, `M1` checks stabilizer of `{0..11, d1_x0}` fixing `x1`. `dyn_tri_after` emits a bijection of remaining 29 orbits (`x0^1` then 14 mate pairs). |
| **R2-1** | Row-enumeration domain bounds (`Q∈{0,1,2}`, `S∈{±1,0}`, `KEmptyQ`, unique partner, row sum ≤ 12, `(Ue)` cap/force, `(So)` force/L3, D1 `hier` tier 1/2) | `enumerate_rows<7>` 3410–3477, `Gen<7>::rec` 3300–3308 | `Z2R00CombCuts.{sys_le2,sys_Srange,sys_QS,KEmptyQ,mate_char,Mq_mate,two_unique,sys_row,sys_Ue,sys_U,sys_So,line_card,l3_w}`, `Z2D1Reduction.hier_consequences_of_min` — **PROVED (choice-free)** | Exact. `(x/2)==(w/2) ⇒ ub=1` is `KEmptyQ`; `hier.tier>=1 && MQ[x][w]==1 ⇒ ub≤1`; `hier.tier>=2 && (x^1)==w ⇒ ub=0` (`x>=12`). Forced line completion fires iff `st.ecount[e]+1 == 12`. |
| **R2-2** | Inline right-to-left F7 RREF equations | `enumerate_rows<7>` 3489–3566, `Gen<7>::rec` 3280–3294 | `R00CVSchurBridge.kernel_reject`, `R13Bridge.r13_principal_submatrix_rank_le` — **PROVED (classical)** | Exact. Active strictly at `st.f7.rank >= 12` (never rank 11): any kernel vector $v$ with $v \cdot c_x \not\equiv 0 \pmod 7$ raises symmetric rank by +2 to $\ge 14 > 13$. Algebra: `C[0] - 4s ≡ C[0] + 3s ≡ 0 (mod 7) ⇔ s ≡ 2·C[0] (mod 7)` (line 3515). Injective map `{-1,0,1} ↔ {6,0,1} mod 7`. |
| **R2-3** | Backtracking `(U)/(S)` bounds (`Bx/Ax`, `asg` pairs), `x`-line L3 & completed-line `(Ue)/(So)` | `Gen<7>::rec` 3309–3358 (init 3568–3602) | `Z2KNonEmptyReduction.pair_bounds_US`, `Z2R00CombCuts.{S_bound,l3_x,sys_Ue,sys_So,line_card}` — **PROVED (choice-free)** | Exact. Mid-recursion `Bx[u] ≥ |Ax[u]|` with equal parity is sound even before `u` is assigned because every individual $(Q,S)$ entry and product satisfies $Q \ge |S|$ and $Q \equiv S \pmod 2$. `closes[pos]` fires at the last placed orbit of any line complete in `st ∪ {x}`. |
| **R3-1** | Combinatorial lookahead L3, L4, L5 | `l345_extend<7>` 4138–4224 (called 4241) | `Z2R00CombCuts.{l3_x,l3_w,l4_x,l4_w,unpl_identity,l5_xw,l5_ww,l5_pairSupply}` — **PROVED (choice-free)** | Exact. `unpl[e] = 12 - st.ecount[e] - E[e][x]`; `sup = unpl[e] + (unpl[e]>0 && !h2 ? 1 : 0)`; `bnd = min(Ra + (h2_b ? 0 : 2), Rb + (h2_a ? 0 : 2))`. |
| **R3-2** | Quotient & line-completion laws (`hier.no_c4`, `arc_partner`, `a1_star_cross`, `a3`, `arc`, `b1` `off==2`, `odd` cycle, `bu3`) | `laws_extend<7>` 3024–3227 (called 4245) | `Z2D1Reduction.hier_consequences_of_min`, `Z2SingleArc.{arc_partner,arc_disjoint}`, `Z2BaseAB.{a1_star_cross,b1_not_five}`, `R00CVQuotient.{a3_quot,line_cycle_even,no_odd_line_cycle}`, `Z2BlockUnion3.no_block_union3_sys` — **PROVED (choice-free)** | Exact. `hier.no_c4` checks 4 distinct orbits on line `v != 0` containing `x`. `b1`/`odd`/`bu3` run only on completed lines `st.ecount[e]+1 == 12`. Note: `bu3` (lines 3215–3223) checks all placed `w ∉ inside` (strictly weaker than `no_block_union3_sys`, which only requires `w` on line `e`, hence 100% sound). |
| **R3-3** | Incremental F7 R13 + rank-13 Legendre QR mod 7 | `expand_orbit` 4249 → `extend_f7_copy_ok` 2967–2976 → `f7_extend` 1754–1850 | `R13Bridge.r13_principal_submatrix_rank_le`, `R13Downstream.r13_leg_pivot_qr7`, `R00CVArith.{det_border,det_border1,det_border2_isotropic}`, `R00CVSchurBridge.{r11_border_reject,r12_border_reject_nonsq,kernel_reject,r13_schur_nonzero_reject}` — **PROVED (classical)** | Exact. Handles rank +0, +1 (Schur `inv + s⁻¹ v vᵀ`, `det·s`), and +2 (isotropic $2 \times 2$ Schur `[[0,d],[d,s]]`, `det·(-d²)`) algebraically identically to `det_border1` / `det_border2_isotropic`. Rejects iff `nr > 13` or (`nr == 13 && !is_qr(det)`). |
| **R3-4** | Per-child 7-adic Leg49, Rank2_49, Val7_Odd | `mod49_343_row` 3617–3644 → `build_mod49_state` 1925–2016 + `check_mod49_343_candidate` 2076–2171 (called 4254) | `R00CVArith.{newton_ring,newton_step_reduced,right_inv_of_left_inv_mod}`, `R00CVSchurBridge.{code_leg49_r13,code_rank2_49_r13,code_val7_diag_r13,code_val7_pair_r13,code_leg49_r12,code_rank2_49_r12}` — **PROVED (classical)** | Exact. `Val7_Odd` strictly disabled at `r == 12`. At `r == 12`, skips if `d49 % 7 != 0` or any `r49 % 7 != 0` (discharging divisibility hypotheses of `code_leg49_r12` / `code_rank2_49_r12`). `Rank2_49` uses direct Gaussian elimination `rank_f7(S_ext, k+1) > 2`. Parent `s49 % 7 == 0` verified loudly (`die`). |
| **R3-5** | CD08 PSD + rank cap (`sQ, sS ≤ 15`; `rS, rQ ≤ 20`) | `cd08_row` 3647–3734 → `try_interval_cholesky_pd` / `parent_factor` / `decide_iv` / `psd_weak` (called 4264) | `Z2CD08.no_sys_of_{psd,rank}_{sS,sQ,rS,rQ}` — **PROVED (choice-free)**; `R00CVCert.{quad_border_adj_neg,quad_border_ker_neg}`, `R00CVQuadIndex.no_sys_of_{dx,ker,det}_{sS,sQ,rS,rQ}` — **PROVED (classical)** | Exact. Exact kernel verification `verify_exact_kernel` (`M·k = 0`) + certified outward-rounded interval Schur complement + exact integer Bareiss fallback (`bareiss_i128` → `bareiss_big`). |
| **R3-6** | `Corank0_Sq` (all 4 proj), `MsSExactSquare` (`sS` rk 15), `W15` Hasse corank 0 & 1 (`sS` rk 14, 15) | `v3_exact_row<7>` 3783–3841 → `xpiv_build`, `border_minor`, `corank0_sq_ok`, `w15_parent`, `w15_child` (called 4265) | `Corank0SqBridge.{corank0_sq_M_{sQ,sS,rS,rQ},prime_to_lam_part_is_sq,border1_det}`, `MsSExactSquare.msS_minor_isSquare`, `HilbertReciprocityW15.{pivot15_leadingMinors_hasse,pivot14_leadingMinors_hasse}`, `MsSHasseW15Bridge.{pivot15_hasW15Data,pivot14_hasW15Data}` — **PROVED (classical)** | Exact. Runs only after `cd08_row` passes (all minors $\ge 0$; `sg < 0` dies; `sg == 0` skips). `corank0_sq_ok` strips primes of `LAM[p]` (or none for `exact=true`) in GMP. `w15_child` checks $D_{15}$ square at rk 15, and Serre's Hilbert product at $\{2, 7\} \cup \{\text{odd } p : 2 \nmid v_p(D_k)\}$ against $c_2 = c_7 = -1$, $c_p = +1$. No corank-2 (rk 13) rule. |
| **R4-1** | `Sylvester2_Mate` direct carried-row lookahead (`sQ`, `sS`) | `sylv_filter<7>` 4442–4742 → `sylv_pair_ok` 4366–4438, `adj_i128`, `dotA` (called 4899–4902) | `Z2R00CombCuts.{sys_Ue,sys_So,sys_row,l3_x,l3_w,KEmptyQ}`, `Z2KNonEmptyReduction.pair_bounds_US`, `Z2D1Reduction.hier_consequences_of_min` — **PROVED (choice-free)**; `Corank0SqBridge.{sylvester_border2_submatrix,sylvester2_mate_M_{sQ,sS}}`, `MsSExactSquare.sylvester2_mate_M_sS_exact_sq`, `HilbertReciprocityW15.pivot15_leadingMinors_hasse`, `R00CVQuadIndex.no_sys_of_{dx,det}_{sQ,sS}` — **PROVED (classical)** | Exact. Active at `d >= 2` when `order[d+1] == (order[d] ^ 1)`. `carried = expand_orbit(st, y, ...)` is a valid superset of mate rows on `st`. Tests `(qq, ss) ∈ {(0,0),(1,-1),(1,+1)}` (or `{(0,0)}` at `tier>=2`). Under `kSylvDefault = 2048 \| (1<<19)`, bit 19 skips `US_xw`/`US_yw` at `qq=1` (pure relaxation, sound); bit 2048 enables PSD/rank cap for all parent ranks `r >= 1` (`N < 0` ⇒ non-PSD; `N > 0 && r >= rmax-1` ⇒ rank > `rmax`; `N > 0 && r == rmax-2` ⇒ `D15 = N/D` passes `Corank0_Sq`, `MsSExactSquare`, and `W15` on chain `D1..D13, D14=Dx, D15=N/D`, where `N > 0, Dx ≥ 0, Dy ≥ 0 ⇒ Dx > 0`). |

### 2.3 Independent Catalog Regeneration (Criterion 3 Second Half)
- **Two zero-shared-code enumerators from `QuotientSystem`:** `regen_r00_cleanroom.cpp` (Note 80 §4) vs `trackB_crit3/enum/orbits.cpp` + `filter_compare.py` (`trackB_crit3/REPORT.md` §3). Exact agreement: 42,903,835 labelled even-cycle $Q$ (1,464 classes) → 2,903 $(Q,S)$ classes pre-`bu3` → 55 killed by `bu3` → **2,848 catalog classes** (1,089 `star`, 1,178 `single_arc`, 581 `kneser0`), canonical set difference = **0 and 0** against `r00_all_2848.txt`.
- **Per-block file verification (this audit):** Verified directly via Python that all 2,848 individual input files `scratch/r00_engine_20261129/phase7_d1_engine/data/r00_blocks_2848/b_0000.txt .. b_2847.txt` match `r00_all_2848.txt` root-for-root (`2848/2848`, **0 mismatches**).

---

## 3. Criterion 4 Audit: Control Coverage Matrix for `engine1_d1_v3`

### 3.1 What `engine1_d1_v3`'s Existing Controls Actually Execute
- **Startup self-tests (`main()`, lines 6025–6035):** `rounding_self_test`, `interval_random_test`, `bareiss_self_test` (incl. `elim_ff_u256`), `f7_self_test`, `border_self_test` (200 random rank-deficient Gram matrices testing `parent_factor`, `try_interval_cholesky_pd`, `decide_iv` vs `psd_weak`), `mod49_343_self_test` (`build_mod49_state` + `check_mod49_343_matrix`), `number_theory_self_test` (`is_prime64`, `factor64`, `hilb`), `sym_group_self_test` (`build_sym_elem`).
- **`--controls inputs/controls_suite_v2.txt` (`logs/controls/controls_v3_final.log`, `80/80`, `35/35` frames):**
  - `FRAME` (35 positive: `paley9` ×2, `bvls` ×30, `k3_root0`, `r0_star_trackI`, `r0_star_trackII`; 3 negative: `fault_k3_q3`, `fault_bvls_q3`, `fault_bvls_pm1`) → calls standalone `frame_accept` + `frame_v3_ok` (`corank0_checks 48`, `msS_checks 0`, `w15_checks 0`).
  - `RAWPSD` (6 cases) → calls `psd_weak` (+ 1 `decide_iv` check on `cd08_schur0_exact`).
  - `RAWR13` (5 cases) → calls `r13_raw` (`f7_extend`).
  - `RAWMOD49` (6 cases) + `RAWMOD343` (8 cases) → calls `raw_mod49_343` (`build_mod49_state` + `check_mod49_343_matrix`, **NOT** `check_mod49_343_candidate`).
  - `RULE` (17 cases) → calls `rule_fire` → standalone duplicate `*_viol` functions (lines 5030–5258, **NOT** `laws_extend` or `l345_extend`).
- **`--gate0` (`logs/gate0/gate0_v3_final.log`, 55,737 matrices):**
  - Calls `w15_matrix_verdict_mpz` and cross-checks `w15_matrix_verdict` (`xpiv_build`, `corank0_sq_ok(..., 28, true)`, `w15_parent`, `w15_child`) on 55,641 matrices (`0` disagreements):
    - Rank 14: **1,253 positive (accept)** and **52,025 negative (reject)**, 0 mismatches vs `qf.py`.
    - Rank 15: **194 positive (accept)** and **2,020 negative (reject)**, 0 mismatches vs `qf.py`.
    - Rank 13: 245 cases (63 `qf=0, v3=1`, expected since corank-2 W15 is off).

### 3.2 Active Rule × Control Coverage Matrix (`engine1_d1_v3`)

| ID | Active Search Rule / Function | Positive Control (on ACTUAL search fn?) | Negative Control (on ACTUAL search fn?) | Gap Classification |
|---|---|---|---|---|
| **R0-1 / R3-3** | `f7_extend` / `extend_f7_copy_ok` (R13 + QR7) | **Partial:** `RAWR13` (2 pass), `FRAME` (35 pass) run `f7_extend`; `extend_f7_copy_ok` not called directly | **Partial:** `RAWR13` (3 reject), `f7_self_test` run `f7_extend` | **ADVISORY** (`extend_f7_copy_ok` is a 9-line wrapper over `f7_extend`) |
| **R0-2 / R3-4** | `mod49_343_row` → `check_mod49_343_candidate` (Leg49, Rank2_49, Val7_Odd at `r=12, 13`) | **NO** (`RAWMOD49`/`343` call `check_mod49_343_matrix`, NOT `check_mod49_343_candidate`) | **NO** (0 calls to `check_mod49_343_candidate` in controls/selftest; 239.5M kills in `cal24`) | **BLOCKER (C4-3)** — separate candidate-bordering code path (`r=13` & `r=12`, lines 2076–2171) is untested by controls |
| **R0-3** | `compute_hier` + `hier` cuts (`tier 1/2`, `no_c4`) | **NO** (`hier_noc4_pass` calls standalone `hier_noc4_viol`, NOT `compute_hier` / `enumerate_rows` / `laws_extend`) | **NO** (`hier_noc4_reject` calls `hier_noc4_viol`; `tier 1/2` cuts have 0 controls) | **BLOCKER (C4-3)** |
| **R1-1 / R1-2** | `compute_stab_r0` + `reduce_by` (D0/D1 symmetry) | **Partial:** `sym_group_self_test` tests `build_sym_elem`; **0** controls call `compute_stab_r0` or `reduce_by` | **NO** (0 controls test orbit deduplication / stabilizer rejection) | **BLOCKER (C4-3)** |
| **R2-1 / R2-2 / R2-3** | `enumerate_rows<7>` + `Gen<7>::rec` (domain, inline F7 RREF, `Bx/Ax`, `asg`, `L3`, `closes`) | **NO** (0 controls call `enumerate_rows`; none of the 35 positive frames are replayed) | **NO** (0 negative controls call `enumerate_rows`) | **BLOCKER (C4-3)** |
| **R3-1** | `l345_extend<7>` (L3, L4, L5) | **NO** (0 calls anywhere in controls) | **NO** (0 calls anywhere in controls; note `laws=0` on `cal24` at depth $\le 4$) | **BLOCKER (C4-3)** |
| **R3-2** | `laws_extend<7>` (`a3`, `arc`, `arc_partner`, `star_cross`, `b1`, `odd`, `bu3`, `hier.no_c4`) | **NO** (`RULE` calls standalone `*_viol` duplicates, NOT `laws_extend`) | **NO** (`RULE` calls standalone `*_viol` duplicates, NOT `laws_extend`) | **BLOCKER (C4-3)** |
| **R3-5** | `cd08_row` (`try_interval_cholesky_pd`, `parent_factor`, `decide_iv`, `psd_weak`) | **Partial:** `border_self_test` tests `try_interval_cholesky_pd`, `parent_factor`, `decide_iv` on 200 random Gram matrices; `cd08_row` wrapper not called | **Partial:** `border_self_test` + `RAWPSD` (4 reject); `cd08_row` wrapper not called | **ADVISORY** (core functions well-tested; replay through `cd08_row` closes wrapper) |
| **R3-6a** | `v3_exact_row` → `border_minor` (`_i128` / `_mpz`) | **NO** (0 calls to `v3_exact_row` or `border_minor*` in controls/selftest/gate0) | **NO** (0 calls to `v3_exact_row` or `border_minor*`) | **BLOCKER (C4-1)** |
| **R3-6b** | `Corank0_Sq` (`corank0_sq_ok(..., false)` for `sQ, sS, rS, rQ`) | **Partial:** `frame_v3_ok` runs 48 positive checks on `paley9` (`M=2`) & `bvls` (`M=11`); **0** at `M=7` / via `v3_exact_row` | **NO — ZERO negative controls anywhere** (`frame_v3_ok` only runs on `expect!=0`, `gate0` only runs `exact=true`; 91,361 kills in `cal24`) | **BLOCKER (C4-2)** |
| **R3-6c** | `MsSExactSquare` (`corank0_sq_ok(..., 28, true)` via `v3_exact_row`) | **Partial:** Gate 0 tests `w15_matrix_verdict` on 194 rank-15 accepts (synthetic/search positives); **0** via `v3_exact_row` (`msS_checks 0` on 35 frames) | **Partial:** Gate 0 tests `w15_matrix_verdict` on 2,020 rank-15 rejects; **0** via `v3_exact_row` (12,777 kills in `cal24`) | **BLOCKER (C4-1)** (search call site `v3_exact_row` untested; math formally PROVED in Lean) |
| **R3-6d** | `W15` Hasse corank 0 & 1 (`w15_parent`, `w15_child` via `v3_exact_row`) | **Partial:** Gate 0 tests `w15_parent`/`w15_child` on 1,253 rk-14 + 194 rk-15 accepts; **0** via `v3_exact_row` (`w15_checks 0` on 35 frames) | **Partial:** Gate 0 tests 52,025 rk-14 + 2,020 rk-15 rejects (`p=2, 7, odd`); **0** via `v3_exact_row` (170.7M kills in `cal24`) | **BLOCKER (C4-1)** (search call site `v3_exact_row` untested; math formally PROVED in Lean) |
| **R4-1** | `sylv_filter<7>` + `sylv_pair_ok` + `adj_i128` + `dotA` (direct carried-row precomputation, `N = Dx·Dy − B²`, rank cap, `Corank0_Sq`, `MsSExactSquare`, `W15` at rk 15) | **NO — ZERO positive controls anywhere** | **NO — ZERO negative controls anywhere** (36.66M kills in `cal24`; `cal24` parity is Criterion 2, not Criterion 4) | **BLOCKER (C4-1)** |

---

## 4. Minimal Standalone Plan to Close All Criterion 4 Blockers (Zero Edits to `engine1_d1_v3.cpp`)

Because `engine1_d1_v3.cpp` has **zero mathematical or arithmetic bugs**, **do not edit `engine1_d1_v3.cpp`**. All three Criterion 4 blockers (**C4-1**, **C4-2**, **C4-3**) can be closed cleanly in a standalone external C++ harness (e.g., `controls_search_e1_v3.cpp`) that compiles unchanged `engine1_d1_v3.cpp` via:
```cpp
#define main engine1_v3_orig_main
#include "../trackA_e1_v3/engine1_d1_v3.cpp"
#undef main
```
with the exact same flags (`-O3 -std=c++20 -fno-fast-math -ffp-contract=off -frounding-math -lgmp`) and executes the **actual search functions**:

1. **Replay of known positive solutions & `m=7` partial frames through search functions (closes C4-3 positives):**
   - Step-by-step replay of `paley9` (`M=2`), all 10 `bvls` full frames (`M=11`), and the 3 `m=7` partial frames (`k3_root0`, `r0_star_trackI`, `r0_star_trackII`) through `enumerate_rows<M>`, `l345_extend<M>`, `laws_extend<M>`, `extend_f7_copy_ok`, `mod49_343_row`, `cd08_row`, `v3_exact_row`, `compute_hier`, `compute_stab_r0`, `reduce_by` — asserting the true row is **always generated and accepted** at every step and `reduce_by` preserves a `Stab`-equivalent image.
2. **Direct unit & synthetic controls for `v3_exact_row`, `border_minor`, `adj_i128`, `dotA`, `sylv_filter`, `sylv_pair_ok` (closes C4-1 & C4-2):**
   - `border_minor_i128` vs `border_minor_mpz` exact agreement on PSD + overflow-forced (`xp.big = true`) blocks.
   - `adj_i128` identity check $M_P \cdot \text{adj}(M_P) = D \cdot I$ and symmetry on PD blocks of `sQ`, `sS` up to rank 15.
   - `corank0_sq_ok(..., false)` **negative controls** for all 4 projectors (`LAM = 14, 28, 21, 105`, e.g., non-square prime-to-$\lambda$ cofactor $3, 5, 11, 13$) and **positive controls** (square × $\lambda$-factors), plus `v3_exact_row` called directly on rank-13→14 and rank-14→15 (`sQ`, `sS`) and rank-19→20 (`rS`, `rQ`) states (using Gate 0 rank-14/15 positive & negative matrices embedded into `XNode`/`St<7>` or direct `v3_exact_row` / `sylv_pair_ok` calls).
   - `sylv_filter` & `sylv_pair_ok`:
     - Positive control: valid mate pair $(x, x^1)$ with known PSD/rank-15/W15-accepting completion passes `sylv_pair_ok` and `sylv_filter` keeps the true `x`-row.
     - Negative controls: fault-injecting each branch of `sylv_filter`/`sylv_pair_ok` (`w_ok` line cap / L3 / completion, `ww_ok` `(U)/(S)`, `dq_yx` `(U)/(S)`, `N < 0` non-PSD, `N > 0 && r == 14` rank cap, `Corank0_Sq` reject on `sQ`, `MsSExactSquare` reject on `sS`, `W15` reject at `p = 2`, `p = 7`, and odd `p` on `D14 = Dx, D15 = N/D`) and verifying each rejects.
3. **Search-function fault-injection negative controls (closes C4-3 negatives):**
   - Feed every negative case from `controls_suite_v2.txt` (`a3`, `arc`, `arc_partner`, `star_cross`, `b1`, `odd`, `bu3`, `hier.no_c4`, `L3`, `L4`, `L5`, `Leg49` at `r=12, 13`, `Rank2_49` at `r=12, 13`, `Val7_Odd` diag & deg-2×2 at `r=13`, plus `Val7_Odd` must-pass at `r=12`, plus inline F7 RREF rank-12/13 kill) into the **actual search functions** (`enumerate_rows<7>`, `l345_extend<7>`, `laws_extend<7>`, `mod49_343_row<7>`, `cd08_row<7>`) and verify exact accept/reject outcomes.
4. **CLI black-box ablation & `--self-audit` on `engine1_d1_v3` (zero code changes):**
   - Run `engine1_d1_v3 --mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2` on 3 small blocks across all 3 strata (`b_0544` `star`, `b_1089` `single_arc`, `b_2267` `kneser0`) with:
     - `--self-audit` (cross-checks interval CD08 decisions against exact Bareiss in live DFS),
     - `--mate-sylv-off` (confirms `survivors = 0` without `sylv_filter`),
     - `--corank0-off` (confirms `survivors = 0` without `Corank0_Sq`),
     - `--sylv-mask 2048` (strict `US_xw`/`US_yw` mode vs default `2048 | (1 << 19)`).

---

## 5. Pre-Deployment Checklist for `omarchy` Run 1 (Unchanged `engine1_d1_v3.cpp`)

1. Verify source SHA-256 on `omarchy` equals `fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c`.
2. Compile with `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp`; record compiler version, exact command, exit code `0`, `0` warnings, and binary SHA-256.
3. Run an x86_64 `objdump -d` FP audit on the compiled Linux binary confirming `0` x87/SSE/AVX FP arithmetic instructions in all `V3_EXACT` symbols.
4. Run `--controls` (`80/80`, `35/35`, `SELFTEST ok`) and `--gate0` (`0` mismatches on rank 14 & 15, `0` unfactored) on the Linux binary before launching the 2,386-block queue.
5. Launch every block with the exact Run 1 flags:
   `--mode D1 --order d1 --msS-exact-sq --hasse-w15-full --no-w15-corank2 <b_XXXX.txt>`
   (never rely on `main()` defaults).
6. After completion, verify across all 2,848 block logs: `EXIT 0`, `SELFTEST ok`, `survivors = 0`, `uncertified_float_rejects 0`, `unfactored 0`, and close Criterion 4 (§4) before claiming **COMPUTATIONALLY VERIFIED** under `AGENTS.md` §2.

---

## 6. Addendum (2026-12-06 16:09 CET): Criterion 4 Blockers C4-1 / C4-2 / C4-3 Closed

The external Criterion 4 harness proposed in §4 has now been built, executed, and audited in `../controls_e1_v3/` (`../controls_e1_v3/REPORT.md`, `sha256_manifest.txt` 43/43 OK) with **zero edits to `engine1_d1_v3.cpp`** (`sha256: fd7391afcfac3647acb73f6ac00623f5d7814027935365b43c06a80da640f01c` unchanged) and **zero warnings** under `-O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math -lgmp`:

- **Determinism:** native vs. LLVM-instrumented stdout SHA-256 identical across all 4 control modes (`4/4` match).
- **Direct search-function controls + independent GMP oracles:** **5,303 PASS, 0 FAIL, 115,146 `ORACLE_CHECKS`, `0 ORACLE_FAILS`** (`replay`: 35/35 frames, 896 steps, 40,536 `--self-audit` checks, 7 roots across all 4 `(tier, no_c4)` cases + `reduce_by` dedup; `neg_comb`: `enumerate_rows<7>`, `l345_extend<7>`, `laws_extend<7>`, `check_mod49_343_candidate`, `mod49_343_row<7>`, `cd08_row<7>`; `v3_exact`: `border_minor_i128`/`_mpz`, `corank0_sq_ok` `exact=false` across all 4 `LAM` values positive & negative, `v3_exact_row<7>`; `sylv`: `adj_i128`, `dotA`, `sylv_pair_ok`, `sylv_filter<7>`).
- **CLI black-box ablation & `--self-audit`:** `15/15` runs on unchanged `../trackA_e1_v3/build/engine1_d1_v3` across `b_0544` (`star`), `b_1089` (`single_arc`), `b_2267` (`kneser0`) (`baseline`, `--self-audit`, `--corank0-off`, `--sylv-mask 2048`, `--mate-sylv-off`) exited `0` with `SELFTEST ok`, `survivors = 0`, `unfactored = 0`, and bit-for-bit identical `R`-lines under `SELF_AUDIT 1`.
- **LLVM coverage (`engine1_d1_v3.cpp`):** `69.22%` lines / `65.17%` regions (controls only), `83.54%` lines / `77.35%` regions (controls + `dfs_smoke`), with `90%–100%` line coverage across all previously-uncovered active search functions.

**Updated Criterion Status for `engine1_d1_v3.cpp` (pre-Run-1 on `omarchy`):**
- **Criterion 1:** MET (pending Linux x86-64 build + `fp_audit_x86.py` + `--controls`/`--gate0` gate on `omarchy`).
- **Criterion 3:** MET (15/15 rule groups mapped to PROVED Lean theorems; 2,848/2,848 independent catalog verified).
- **Criterion 4:** **MET** (C4-1, C4-2, and C4-3 closed; rules without natural $m=7$ full-completion instances covered jointly by Lean proofs and verified synthetic/partial positives per `AGENTS.md` §2).
- **Criteria 2 & 5:** **PENDING** full 2,848-block execution of Run 2 (`omarchy`, currently `2,228/2,848`) and Run 1 (`462 ⊔ 2,386`), cross-pool verification, and final `proofs/z2_r00_cv/` archiving. Mathematical status of `r00` / `hZ2` remains **PENDING**.
