# Note 84 — Wave 6: Lean Hilbert symbol / Hasse–Witt / reciprocity bridge for `W15`, `engine2_d1_v5`, and the `omarchy` switch analysis

**Date:** 2026-12-05
**Branch:** `feat/aut-trivial-reduction` (parent commit `b972318`)
**Global status:** `r00` ($K = \emptyset$), `hZ2` and the `3K_2` conjecture remain **PENDING**. Nothing in this note refutes a `QuotientSystem` or closes a block mathematically.

---

## 1. Summary (five-state taxonomy)

| Artifact | Result | Status |
|---|---|---|
| `ConwayLattice/ConwayLattice/BareissTelescoping.lean` (55 public theorems) | Formula-defined Hilbert symbol `hilbertSym p hp` (Serre, ch. III Thm 1, on `a.num * a.den`), its algebraic laws, `hilbertSym_two_eq_hil2`, leading-minor diagonalisation `isCongr_leadingMinors`, telescoping `hasse_telescope`, `hasse_leadingMinors`, `hasse_telescope_corank_one`, `hasse_incremental` | **PROVED (classical)** for 52; **PROVED (choice-free)** for `neg_one_pow_epsS`, `hil2_mul_left` `[propext, Quot.sound]` and `hil2_comm` `[propext]` |
| `ConwayLattice/ConwayLattice/HasseWittInvariance.lean` (18) | Steinberg relation `hilbertSym_one_sub`, Witt chain equivalence `chainEquiv_iff_isCongr`, rational congruence invariance of the Hasse invariant `hasse_congr_eq`, `hasse_of_isCongr_leadingMinors` | **PROVED (classical)**, all 18 |
| `ConwayLattice/ConwayLattice/HilbertReciprocity.lean` (20) | `hilbert_reciprocity` ($\prod_{p\in S}(a,b)_p = (a,b)_\infty$ for nonzero rationals, $S \ni 2$ containing every prime of `intRep a`, `intRep b`), `hasse_reciprocity_pos`, `hasse_eq_one_of_not_dvd_det`, `PosQ` lemmas | **PROVED (classical)** for 19; `hilbertInf_symm` **PROVED (choice-free)** `[propext, Quot.sound]` |
| `ConwayLattice/ConwayLattice/HilbertReciprocityW15.lean` (9) | For every `QuotientSystem Q S` and every prime $p$: `rank22_hasse`; corank 0 `pivot15_leadingMinors_hasse`; corank 1 `pivot14_leadingMinors_hasse` (statements in §2.2) | **PROVED (classical)**, all 9 |
| `engine2_d1_v5` (`scratch/r00_wave6_20261205/track1_v5_hasse_w15/`) | Clean-room Engine 2 with exact `W15` Hasse pruning on `M_sS`; Gate 0 0 mismatches vs `qf.py`; all 24 `cal24` blocks finish with 0 survivors | **EXPLORED** (single engine) |
| `r00`, `hZ2` | — | **PENDING** |

The axiom sets above are the `#print axioms` output of the promoted files (§2.1), not copied from the worker report.

---

## 2. Track 2: promoted Lean modules

### 2.1 Promotion and re-verification

Source: `scratch/r00_wave6_20261205/track2_lean_hilbert_witt/` (`shasum -a 256 -c sha256_manifest.txt`: 14/14 OK). The only edit on promotion is the import path (`import BareissTelescoping` → `import ConwayLattice.BareissTelescoping`, likewise for `HasseWittInvariance` and `HilbertReciprocity`); `BareissTelescoping.lean` is byte-identical.

Each module was built and checked on its own, in dependency order, with no other Lean or benchmark process running (`scratch/r00_wave6_20261205/promoted_lean_verify.log`):

| Module | `lake build` | `lake env lean` | rc | warnings / errors / `sorryAx` | `#print axioms` lines | max RSS | peak footprint |
|---|---|---|---|---|---|---|---|
| `BareissTelescoping` | OK (1,942 jobs) | `-M3072 -j1`, 12.3 s | 0 | 0 / 0 / 0 | 55 | 2.21 GB | 136 MB |
| `HasseWittInvariance` | OK | `-M3072 -j1`, 7.1 s | 0 | 0 / 0 / 0 | 18 | 2.26 GB | 136 MB |
| `HilbertReciprocity` | OK | `-M3072 -j1`, 6.8 s | 0 | 0 / 0 / 0 | 20 | 2.81 GB | 136 MB |
| `HilbertReciprocityW15` | OK | `-M4096 -j1`, 15.6 s | 0 | 0 / 0 / 0 | 9 | 3.27 GB | 136 MB |

All 102 axiom sets are subsets of `[propext, Classical.choice, Quot.sound]`; 98 contain `Classical.choice`. No `sorry` token, no project `axiom`. The 36 `private` lemmas carry no `#print axioms` line; they are covered transitively by the public theorems.

### 2.2 What the bridge states

With $c_p = -1$ for $p \in \{2,7\}$ and $c_p = +1$ otherwise (`w15c`), for every `QuotientSystem Q S`, every prime $p$, and every $P : \mathrm{Fin}\,15 \to \mathrm{Fin}\,42$ with $\det(M_{sS}|_{P,P}) \ne 0$:
$$\text{all } D_k \ne 0 \quad\text{and}\quad \prod_{1\le k<15} (D_k, -D_{k+1})_p = c_p ,$$
and for every $P : \mathrm{Fin}\,14 \to \mathrm{Fin}\,42$ with $\det(M_{sS}|_{P,P}) \ne 0$:
$$\Bigl(\prod_{1\le k<14} (D_k, -D_{k+1})_p\Bigr)\cdot (D_{14}, -1)_p = c_p ,$$
where $D_k$ is the $k$-th leading principal minor of $M_{sS}|_{P,P}$ in the order given by $P$ and $(\cdot,\cdot)_p$ is `hilbertSym`.

Proof route (read line by line; not circular): `rank22_diag_pos` (from `MsSHasse2Adic`/`MsSHasseW15Bridge`, Note 83) gives an odd positive diagonalisation of the rank-22 lattice with `hasse2 = -1`; `hasse_congr_eq` transports the Hasse invariant along rational congruence; $p \nmid 7$ odd gives $+1$ by `hasse_eq_one_of_not_dvd_det` ($\det$ is a power of 7 by `sys.hA_det`); $p = 7$ follows from `hasse_reciprocity_pos`. The pivots inherit the invariant through `rank22_congr_pivot` / `rank22_congr_pivot14` (removing $I_7$ by `hasse_cons_one`), and `exists_diag_hasse_leadingMinors` / `hasse_telescope_corank_one` turn it into the Bareiss form.

### 2.3 Scope limits

- `hilbertSym` is **defined** by Serre's explicit formula. Its identification with the solvability symbol of $z^2 = ax^2 + by^2$ over $\mathbb{Q}_p$ is not formalized, and neither is Hasse–Minkowski. Neither is needed for the corank-0/1 pruning rules: the theorems above are statements about the formula-defined symbol evaluated on minors of $M_{sS}$, and that is exactly what the engine computes.
- Link to C++: the engine's symbols are matched to `qf.py` by Gate 0 (§3.2), and `hilbertSym` is matched to `qf.py` on 3,920 symbols, 0 mismatches (`control_compare.log`, Track 2). Both comparisons are tests (EXPLORED), not proofs of the C++ code.
- The engine's **corank-2 rule (rank 13)** is not covered by these modules; see §3.3.

---

## 3. Track 1: `engine2_d1_v5` (EXPLORED)

Workdir `scratch/r00_wave6_20261205/track1_v5_hasse_w15/`, `shasum -a 256 -c sha256_manifest.txt`: 22/22 OK. Built from `engine2_d1_v4.cpp` by two exact-string patch scripts (`build_v5_stage1.py`, `build_v5_stage2.py`). Flags `--hasse-w15-p27` (p = 2, 7 only, no factoring) and `--hasse-w15-full` (adds odd primes dividing the last minor; deterministic 7-base Miller–Rabin for $p < 2^{64}$, Pollard rho; an unfactored cofactor is skipped and counted, never used to reject). Default mode equals v4.

### 3.1 Static and runtime audits (rechecked on disk)

- `engine2_d1_v5.cpp` sha256 `a93f6db8…ecd41`, binary sha256 `ebf19e94…16955`; `build.log` empty (0 warnings).
- `otool -tV`: 0 FP arithmetic instructions under both regexes (103 `fmov` only); `nm -u`: 0 FP runtime symbols.
- ASan + UBSan: 0 findings on controls and full `b_2267`; Apple `leaks --atExit`: 0 leaked bytes.
- Controls: 80/80 + 35/35 positive frames in default, `--hasse-w15-p27` and `--hasse-w15-full`.
- Clean room: the only `engine1` strings in the source and patch scripts are the clean-room statements themselves.

### 3.2 Gate 0 (`gate0_qf_diff.log`)

Harness `gate0_harness.cpp` compiles the engine translation unit and compares `w15_verdict` with `qf.py embed_ok(class_of_gram(B), W15)` on 55,737 cases (`gate0_cases.txt`, sha256 `b11f2ebe…6badc726`): 432 synthetic positives at ranks 13/14/15 (all accepted by `qf.py`), planted and perturbed negatives, `m = 11` frames, all 1,871 `b_2267` D4 states and 53,031 D3 states (stride 25). Rank histogram r13 = 245, r14 = 53,278, r15 = 2,214.

- `full`: 55,737 / 55,737 agree, **0 mismatches**, `unfactored_large_cofactors = 0`.
- `p27`: 0 unsound rejects; 440 cases accepted by p27 and rejected by `qf.py` (p27 is the weaker test, as designed).

### 3.3 Corank-2 rule: hand proof, not in Lean

At rank 13 the engine kills a pivot block $B$ (minors $D_1,\dots,D_{13} > 0$) at a prime $p$ when $c_p(B)\,(D_{13},-1)_p \ne c_p$ **and** $-D_{13}$ is a square in $\mathbb{Q}_p$ ($v_p(D_{13})$ even and the unit part of $-D_{13}$ a square mod 8, resp. a quadratic residue). This rule is active in both `p27` and `full` mode. Soundness argument (by hand): if $B$ is a nonsingular 13-pivot of $M_{sS}$, extend it to a nonsingular 15-pivot $F$ with $B$ as leading block (possible because $M_{sS}$ is positive semidefinite of rank 15; the Lean lemma `exists_pivot15_extension` covers only the step 14 → 15, the step 13 → 14 is part of the hand proof); then $F \cong_{\mathbb{Q}} B \perp \langle a, b\rangle$ with $ab \equiv D_{13}$ modulo squares, since $\det F$ is a square (`msS_minor_isSquare`). Bimultiplicativity gives $\mathrm{hasse}_p(F) = c_p(B)\,(D_{13},-1)_p\,(a,b)_p$, and $(a,b)_p = (a,-D_{13})_p = 1$ when $-D_{13}$ is a local square. Since $\mathrm{hasse}_p(F) = c_p$ by `pivot15_hasse`, the kill condition contradicts the bridge. Every step uses laws already proved for `hilbertSym` (`hilbertSym_mul_left/right`, `hilbertSym_neg_self`, square invariance, `hasse_congr_eq`), plus a local-square lemma for the explicit formula that is not in the repository. **Status of the corank-2 rule: auditable hand proof; Lean formalization PENDING.** Counters do not separate rank-13 kills from rank-14/15 kills, so its contribution to the node reduction is not measured.

### 3.4 Benchmarks

Phase A (serial, `nice 10`, M2): v5 default reproduces v4 node counts exactly on `b_2267`, `b_2752`, `b_0544`, `b_1089` (7,017 / 12,586 / 24,745 / 8,904). `--msS-exact-sq --hasse-w15-full`: 2,117 / 7,945 / 20,772 / 2,134 nodes.

Phase B (`bench_v5_cal24.log`, serial, 100 s cap): 10/24 `cal24` blocks finish with 0 survivors; of the 15 blocks that hit the cap under v4, only `b_816` now finishes (99.7 s).

Phase C (`scratch/r00_wave6_20261205/ext_bench_star_sa/`, same binary sha256, 2,400 s cap, 4 concurrent single-thread processes at `nice 10`, so wall times are inflated by sharing the 4 performance + 4 efficiency cores): the 14 blocks capped in Phase B all finish with 0 survivors, in 130–630 s.

**All 24 `cal24` blocks finish with 0 survivors under `--msS-exact-sq --hasse-w15-full` (EXPLORED, Engine 2 only).**

Contribution of the `W15` gate alone (v5 full vs v4 `--msS-exact-sq`, blocks finished by both): `b_1089` 8,864 → 2,134 and `b_2267` 6,944 → 2,117; on `star`/`single_arc` blocks it removes 4–28% (`b_0` 34,187 → 31,430, `b_272` 80,255 → 64,029, `b_544` 21,590 → 20,772, `b_680` 73,873 → 53,172, `b_1825` 49,741 → 45,579, `b_2119` 100,351 → 88,005). Most of the gap to Engine 1 (§4) comes from cuts already in v4 (`Corank0_Sq`, all-strata `Sylvester2_Mate`, carry).

---

## 4. `omarchy` switch analysis (handoff §5.2)

### 4.1 Reference times

The `cal24` reference on `omarchy` (`runs/run1_e1_d1/cal24.out`, copied read-only to `ext_bench_star_sa/omarchy_cal24_e1v1.out`) was produced by `build/engine1_d1_gcc` (v1), not by `engine1_d1_v2_gcc`: its header reads `POOL START: binary=engine1_d1_gcc`, and Run 1 switched to v2 from block 25 on. The handoff statement that these are `engine1_d1_v2_gcc` times is false according to the current state of the repository and of `omarchy`. No `star`/`single_arc` block has been run under v2. Run 1's per-worker rate under v2 (≈ 1.28k nodes/s) is close to v1's on `cal24` (1.04–1.47k nodes/s/core), but a v1→v2 node-count change on these strata is unmeasured.

### 4.2 Measured ratios (`ext_bench_star_sa/ratios.md`, computed by `compute_ratios.py` from the logs)

| Stratum | e1_v1 nodes | e1_v1 s (omarchy, 16 workers) | v5 nodes | v5 s (M2) | Node ratio | Raw wall ratio | Min per-block node ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| `star` (8) | 42,017,160 | 38,439 | 820,401 | 968 | 51.2× | 39.7× | 9.7× (`b_544`) |
| `single_arc` (8) | 48,756,094 | 46,754 | 1,139,827 | 1,301 | 42.8× | 35.9× | 21.3× (`b_1089`) |
| `kneser0` (8) | 112,713,073 | 76,877 | 1,843,709 | 2,249 | 61.1× | 34.2× | 30.2× (`b_2267`) |
| **`star` + `single_arc`** | 90,773,254 | 85,192 | 1,960,228 | 2,269 | **46.3×** | **37.6×** | |
| all 24 | 203,486,327 | 162,069 | 3,803,937 | 4,518 | 53.5× | 35.9× | |

Raw wall ratios compare an M2 core (partly shared) with one of 16 hyper-threaded workers on the i9-9900KF, with no hardware correction. Per node, v5 on the M2 costs 0.3–1.3 ms and e1_v1 on `omarchy` 0.6–1.1 ms. If v5 were 3× slower per node on a loaded `omarchy` worker than on the M2 (a pessimistic assumption, not a measurement), the `star` + `single_arc` ratio would still be ≈ 12.5×.

### 4.3 Decision under the §5.2 matrix

The measured `star` + `single_arc` ratio (37.6× raw, ≥ 12× under the pessimistic correction) falls in the **≥ 8× row: switch**. Projected `omarchy` wall time for Run 1's remaining queue (≈ 263 h at the v2 rate, ~1,245 blocks, nearly all `star`/`single_arc`) is ≈ 7 h at 37.6× and ≈ 21 h at 12.5×. For the whole 1,678-block Run 1 queue (≈ 86 h done + 263 h remaining at v2), v5 projects to ≈ 10–28 h. The cost of the 1,170 blocks outside that queue has not been measured.

Conditions and limits:
- A v5 run on `omarchy` would be an **EXPLORED** Engine 2 result. It does not replace Run 1 as the independent engine: Criterion 2 needs a clean-room `engine1_d1_v3` with the same certified cuts (handoff §5.3 Stage C) and block-by-block parity.
- Criterion 3 for the `W15` rules: corank 0/1 are now proved in Lean (§2); corank 2 rests on the hand proof of §3.3.
- Criterion 4: no natural $m = 7$ positive frame reaches rank 13–15; the `W15` branches are exercised only by the 432 synthetic positives of Gate 0.
- Before any launch: rebuild with `g++ -O3 -fno-fast-math -ffp-contract=off` on `omarchy`, rerun the FP audit and controls, and time v5 on a few `cal24` blocks there to replace the hardware assumption with a measurement.

**Not executed.** Stopping or modifying Run 1 is left to the user (handoff §1, §5.3). `omarchy` was only read.

---

## 5. `openai/math` audit (archival, EXPLORED)

`scratch/openai_math_audit_20261205/part1_families_001_190.md` (185 families present) and `part2_families_191_end.md` (191 families) cover the 376 families in `CONTENTS.md`. No family gives a theorem that applies to `srg(99,14,1,2)`, `hZ2`, `r00` or `3K_2`. The two bounded probes it proposed, Families `266a` and `173`, were run in Wave 5 and closed (Note 83 §4). Reusable Lean certificate patterns (Families 156, 187, 189) are recorded there. No external Lean code was compiled.

---

## 6. Next steps

1. With the user's decision: Stage A–B of handoff §5.3 (finish in-flight `kneser0`, snapshot Run 1, deploy v5 after an `omarchy`-side audit and timing).
2. Clean-room `engine1_d1_v3` carrying `Corank0_Sq`, `Sylvester2_Mate`, `MsSExactSquare` and `W15` corank 0/1 (Criterion 2).
3. Formalize the corank-2 rule (local-square lemma for the formula symbol + rank-13 extension), or disable it in the CV runs.
