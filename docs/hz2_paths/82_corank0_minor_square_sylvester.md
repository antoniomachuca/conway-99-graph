# Note 82 — Corank-0 Principal-Minor Square Cut, Sylvester $2 \times 2$ Mate-Pair Pruning, Global Rational Class, and Subspace-Arrangement Audit on `r00` (2026-12-05)

- **Branch:** `feat/aut-trivial-reduction`.
- **`r00` ($K = \emptyset$):** **PENDING** (Run 1 active on `omarchy` + Mac overnight; no paper obstruction found).
- **`hZ2` (`NoInvolutionOneFixed`):** **PENDING**.
- **Exclusion of $3K_2$ partner 3-cycles:** **PENDING** (earlier zero-survivor claims retracted below under `AGENTS.md` §3).
- **Promoted Lean 4 formalization (`ConwayLattice/ConwayLattice/Corank0SqBridge.lean`):** **PROVED (classical)** across 16/16 public declarations (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `sorryAx`, `0` custom axioms, `0` warnings; verified in `scratch/r00_round4_20261205/promoted_lean_verify.log`).
- **C++ prototype (`scratch/r00_round4_20261205/bench_r4.cpp`), Python rational-class / Hasse–Minkowski checks, and subspace-arrangement probes:** **EXPLORED**. No cut enters Run 2 without Gate 0 and engine-parity verification.
- **Scope and honesty on mathematical novelty (`AGENTS.md` §1):** The corank-0 principal-minor square identity $\det(M_{P,P}) = \lambda^r (\det U_P)^2 / \operatorname{disc}(L)$ is **not new pure mathematics** — it is a classical consequence of the Gram representation of a rational orthogonal projection $E = M / \lambda$ onto $V = \operatorname{col}_{\mathbb{Q}}(M)$ with saturated integral lattice $L = V \cap \mathbb{Z}^N$ (the same eigenlattice studied in §8). Likewise, Sylvester's $2 \times 2$ border determinant identity and the shorted-operator projector identity (Anderson–Trapp 1975) are classical. The genuine contribution of this note is **algorithmic and formal**: (1) injecting `Corank0_Sq` + `Sylvester2_Mate` into the exact zero-float `r00` search tree (yielding `2.52×–5.16×` wall-clock speedups and `5.11×–18.95×` node reductions across all three `r00` strata on top of `engine2_d1_v3`), (2) formally proving both cuts directly on `Matrix99.Z2Quotient.QuotientSystem Q S` in Lean 4 for Criterion 3, and (3) documenting the sharp global rational class, corank-1 Hasse–Minkowski analysis, subspace-arrangement bounds, and the forensic retraction of the buggy $3K_2$ probe.

---

## 1. Strict Five-State Taxonomy Summary (`AGENTS.md` §2)

| Component | Operational State | Exact Location & Disk Evidence |
|---|---|---|
| `scaled_idem_factor`, `prime_to_lam_part_is_sq`, `border1_det`, `sylvester_border2_det`, `sylvester_border2_submatrix`, `sylvester_corank0_sq`, `M_{sQ,sS,rS,rQ}_sq`, `corank0_sq_M_{sQ,sS,rS,rQ}`, `sylvester2_mate_M_{sQ,sS}` (16 public theorems on `QuotientSystem Q S`) | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`) | `ConwayLattice/ConwayLattice/Corank0SqBridge.lean`; `scratch/r00_round4_20261205/promoted_lean_verify.log` |
| Choice-free algebraic cores (`mul_left_cancel_pos` `[propext]`; `rank1_cross_sq`, `rank1_scaled_idem_factor`, `sylvester_border2_scalar`, `typeI_forces_kneser_sys`, `mate_zero_S_orth_sys` `[propext, Quot.sound]`) | **PROVED (choice-free)** (scratch module) | `scratch/r00_round3_20261204/Round3MinorSquare.lean` |
| `bench_r4` controls (`80/80` `controls_suite_v2.txt`, `35/35` positive frames, `84/84` $m=2,11$ projector determinants) and zero-float arm64 check (`0` FP instructions, `0` warnings) | **EXPLORED** | `scratch/r00_round4_20261205/{controls_repro.log,otool_zero_fp.log}`; `scratch/r00_round3_20261204/audit_repro_20261205.log` |
| Paired single-thread `MODE_D1` benchmarks of `bench_r4` vs `engine2_d1_v3` across all three `r00` strata (`2.52×–5.16×` wall-clock speedup; `b_2339` full tree closed in `378.109s`, `0` survivors) | **EXPLORED** | `scratch/r00_round4_20261205/bench_r4_repro.log`; `sha256_manifest.txt` (`12/12 OK`) |
| Exact perfect-square upgrade on `M_sS` ($\det(M_{sS,PP}) = 2^{18} 7^{15-b_S} u^2$, $b_S$ odd via `r13_of_quotientSystem`) and resolution of `b_2267` `5 vs 3` D4 discrepancy | Paper corollary of `r13_of_quotientSystem` (**PROVED classical**); numeric check **EXPLORED** | `scratch/r00_globalclass_20261205/REPORT.md`; `scratch/r00_round4_20261205/msS_exact_sq_check.log` |
| Corank-1 Hasse–Minkowski rule (`M_sS` class `W15`, det 1, Hasse $-1$ at $\{2,7\}$: `55,036/55,240` D3 and `1,871/1,871` D4 rejected on `b_2267`) | **EXPLORED** (single Python implementation; no $m=7$ positive control at rank $\ge 14$; Lean Hasse proof **PENDING**) | `scratch/r00_globalclass_20261205/REPORT.md` |
| Subspace-arrangement lemmas (`f_S({v}) = 4`, `f_Q({v}) = 3 + c_v`, line rank $12 - c_v$ with `178` `star`/`single_arc` blocks at rank $9$ or $10$, `f(S) = 0` for $|S| \ge 4$, Möbius dead end) | Elementary paper proofs + **EXPLORED** catalog checks | `scratch/r00_subspace_20261205/REPORT.md`, `s04_line0_blocks.out` |
| Earlier `3K_2` `0`-survivor claims (`check_3k2_on_438.cpp` in R3 §3.2; first `check_3k2_r4.log` in R4) | **RETRACTED** (`GPROJ[t]` global-overwrite bug; §6 below) | `scratch/r00_subspace_20261205/REPORT.md` §6.1; `scratch/r00_round4_20261205/check_3k2_r4_fixed.log` |
| Exclusion of $3K_2$ partner 3-cycles, `r00` ($K = \emptyset$), and `hZ2` | **PENDING** | — |

---

## 2. Classical Projection-Minor Square Lemma (`Corank0_Sq`) and Sylvester $2 \times 2$ Cut (`Sylvester2_Mate`)

### 2.1 Elementary Saturated-Basis Proof of `Corank0_Sq` (Formalized in `Corank0SqBridge.lean`)

**Lemma (Classical; Horn & Johnson, *Matrix Analysis*, 2nd ed., ch. 0 for Cauchy–Binet/Sylvester; saturated-lattice Gram form).** Let $M \in \mathbb{Z}^{N \times N}$ be symmetric with $M^2 = \lambda M$ ($\lambda \in \mathbb{Z}_{>0}$) and $\operatorname{tr}(M) = r \lambda$ ($r = \operatorname{rank}_{\mathbb{Q}}(M)$). Let $L := \operatorname{col}_{\mathbb{Q}}(M) \cap \mathbb{Z}^N = \ker_{\mathbb{Z}}(M - \lambda I)$ be the saturated integral eigenlattice. Then there exist $U \in \mathbb{Z}^{N \times r}$, $V \in \mathbb{Z}^{r \times N}$, and $W = V M V^\top \in \mathbb{Z}^{r \times r}$ with $V U = I_r$, $M = U W U^\top$, and $W (U^\top U) = \lambda I_r$. Setting $d := \det(W) = \lambda^r / \operatorname{disc}(L) \in \mathbb{Z}_{>0}$:
1. $d \cdot \det(U^\top U) = \lambda^r$, so $d \mid \lambda^r$.
2. For all $r$-tuples $I, J : \operatorname{Fin} r \to \operatorname{Fin} N$,
   $$\det(M_{I, J}) = d \det(U_I) \det(U_J), \qquad \det(M_{P, P}) = d (\det U_P)^2, \qquad \det(M_{I, I}) \det(M_{J, J}) = (\det M_{I, J})^2.$$
3. Consequently, for every $r$-subset $P$ with $\det(M_{P,P}) > 0$, stripping all prime factors of $\lambda$ from $\det(M_{P,P})$ leaves an exact integer square (`prime_to_lam_part_is_sq`).

*Proof sketch (as mechanized in `ConwayLattice/ConwayLattice/Corank0SqBridge.lean`, zero exterior powers required).* Applying `ConwayLattice.exists_kernel_basis` to $M - \lambda I$ over $\mathbb{Z}$ gives $U \in \mathbb{Z}^{N \times a}$ and $V \in \mathbb{Z}^{a \times N}$ with $V U = I_a$, $M U = \lambda U$, and $U V M = M$. Symmetry $M^\top = M$ yields $M V^\top U^\top = M$, so $W := V M V^\top$ satisfies $M = U W U^\top$ and $W (U^\top U) = \lambda I_a$ entirely over $\mathbb{Z}$. Taking traces gives $r \lambda = \operatorname{tr}(M) = \operatorname{tr}(W U^\top U) = a \lambda$, so $a = r$. Since $V U = I_r$, $U^\top U$ is symmetric positive definite, so $\det(U^\top U) > 0$ (`Matrix.det_pos_of_symm_pos` in `EvenOrthSublattice.lean`), giving $d := \det(W) > 0$ and $d \cdot \det(U^\top U) = \lambda^r$. Restricting $M = U W U^\top$ to $I, J$ gives $M_{I, J} = U_I W U_J^\top$, and `Matrix.det_mul` finishes the claim. $\square$

Applied to `Matrix99.Z2Quotient.QuotientSystem Q S` at $m = 7$:
- `M_sQ = 6I + J - Mq - 2Q` ($\lambda = 14 = 2 \cdot 7$, $r = 15$): `corank0_sq_M_sQ`.
- `M_sS = 12I - G - 4S` ($\lambda = 28 = 2^2 \cdot 7$, $r = 15$): `corank0_sq_M_sS`.
- `M_rS = 12I - G + 3S` ($\lambda = 21 = 3 \cdot 7$, $r = 20$): `corank0_sq_M_rS`.
- `M_rQ = 60I - 4J - 3Mq + 15Q` ($\lambda = 105 = 3 \cdot 5 \cdot 7$, $r = 20$): `corank0_sq_M_rQ`.

**Why $m = 7$ hits corank 0 immediately in search:** On every `kneser0` line ($c_v = 1$), both $M_{sQ}|_{\mathcal{O}_0}$ and $M_{sS}|_{\mathcal{O}_0}$ have rank $11$, so rank $15$ is reached after placing only $4$ off-line orbits (two bases, depth 2–3 in `MODE_D1`). At $m = 11$ ($r = 44$, line rank $19$), corank 0 requires $25$ off-line orbits. Note that on `star` and `single_arc` blocks at $m = 7$, $M_{sQ}|_{\mathcal{O}_0}$ has rank $12 - c_0 \in \{9, 10, 11\}$ (`178` blocks have $c_0 \in \{2, 3\}$; §5 below), while $M_{sS}|_{\mathcal{O}_0}$ always has rank $11$.

### 2.2 General $r \times r$ Sylvester $2 \times 2$ Mate-Pair Border Identity (`Sylvester2_Mate`)

For a symmetric integer matrix $M$, an $r$-pivot $P$ with $D = \det(M_{P,P}) \ne 0$, and two distinct extension orbits $x, y$, block Gaussian elimination over $\mathbb{Z}$ (`sylvester_border2_det`, `sylvester_border2_submatrix`; classically Sylvester's determinant identity, Horn & Johnson ch. 0 / Gantmacher vol. 1 ch. II) proves
$$D \cdot \det\!\bigl(M_{P \cup \{x, y\},\, P \cup \{x, y\}}\bigr) = \Delta_x \Delta_y - \beta^2,$$
where $\Delta_x = D M_{x,x} - c_x^\top \operatorname{adj}(M_{P,P}) c_x$, $\Delta_y = D M_{y,y} - c_y^\top \operatorname{adj}(M_{P,P}) c_y$, and $\beta = D M_{x,y} - c_y^\top \operatorname{adj}(M_{P,P}) c_x$. When $|P| + 2 = r_{\max}$ (specifically $|P| = 13$ at depth 2 in `MODE_D1`), any valid extension to the mate pair $(x, \bar x)$ must satisfy $N := \Delta_x \Delta_{\bar x} - \beta^2 \ge 0$, $D \mid N$, and (when $N > 0$) `Corank0_Sq` on $D_{15} := N / D$ (`sylvester_corank0_sq`, `sylvester2_mate_M_sQ`, `sylvester2_mate_M_sS`), paired with mate-orthogonality and joint `L3`/`L4` feasibility across $q_{x\bar x} \in \{0, 1\}$ (on `star`/`single_arc` strata, $q_{x\bar x} = 1$ with $s_{x\bar x} \in \{-1, +1\}$ is included explicitly).

### 2.3 Fresh Lean 4 Audit on the Promoted Module

Verified inside `ConwayLattice/` with:
```bash
cd ConwayLattice && nice -n 10 lake build ConwayLattice.Corank0SqBridge \
  && nice -n 10 lake env lean -M3072 -j1 ConwayLattice/Corank0SqBridge.lean
```
Recorded in `scratch/r00_round4_20261205/promoted_lean_verify.log`: `PROMOTED_LEAN_EXIT=0`, `0` errors, `0` warnings, `0` `sorryAx`, all 16 `#print axioms` entries equal to `[propext, Classical.choice, Quot.sound]`.

---

## 3. Algorithmic Impact Across All Three `r00` Strata (`bench_r4`, `EXPLORED`)

All figures below are recomputed directly from disk logs in `scratch/r00_round4_20261205/` (`sha256_manifest.txt`: `12/12 OK`):
- **Build & zero-float check:** `clang++ -O3 -std=c++20 -Wall -Wextra -lgmp`, `0` warnings; `otool -tV bench_r4` reports **`0` arm64 FP instructions** (`otool_zero_fp.log`).
- **Controls (`controls_repro.log`):** `CONTROLS_PASS 80 80`, `EXIT 0`, plus `POSITIVE_FRAMES_CD08_R4_PASS 35`. (Also `84/84` projector determinants across $m = 2, 11$ controls pass `Corank0_Sq` in `scratch/r00_round3_20261204/audit_repro_20261205.log`.)
- **Key C++ optimizations in `bench_r4.cpp` over `bench_r3.cpp`:** (i) bit-for-bit carried mate-row lists from depth 2 to depth 3 (`carried_d3`), avoiding redundant enumeration; (ii) lazy `rS`/`rQ` (`t = 2, 3`) Bareiss preparation skipped when `sQ`/`sS`/`Sylvester2_Mate` already refutes the parent (`skipped_rsrq`); (iii) exact 128-bit fast path for `Sylvester2_Mate` with GMP fallback; (iv) all-strata support handling both $q_{x\bar x} = 0$ and $q_{x\bar x} = 1$ (with exact `(U)/(S)` parity and `L3` check inside `expand_from_carried`).

### Paired single-thread benchmarks (`nice -n 10`, Apple M2, `bench_r4_repro.log`)

| Stratum & Block | Configuration | Total nodes | D3 nodes | D4 nodes | D5 nodes | `bareiss_parents` | Wall time (s) | Node cut | Speedup |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `kneser0_noC4` `b_2267` (full) | `e2_v3` baseline | `63,961` | `55,240` | `1,871` | `0` | `48,518` | `14.741` | `1.00×` | `1.00×` |
| `kneser0_noC4` `b_2267` (full) | `bench_r3` | `7,017` | `162` | `5` | `0` | `26,830` | `7.053` | `9.12×` | `2.09×` |
| `kneser0_noC4` `b_2267` (full) | **`bench_r4`** | **`7,017`** | **`162`** | **`5`** | **`0`** | **`14,561`** | **`5.347`** | **`9.12×`** | **`2.76×`** |
| `kneser0_noC4` `b_2752` (full) | `e2_v3` baseline | `155,393` | `108,801` | `34,611` | `0` | `263,572` | `36.759` | `1.00×` | `1.00×` |
| `kneser0_noC4` `b_2752` (full) | `bench_r3` | `12,586` | `517` | `88` | `0` | `45,693` | `10.617` | `12.35×` | `3.46×` |
| `kneser0_noC4` `b_2752` (full) | **`bench_r4`** | **`12,586`** | **`517`** | **`88`** | **`0`** | **`24,991`** | **`7.124`** | **`12.35×`** | **`5.16×`** |
| `kneser0_noC4` `b_2339` (500 D2) | `e2_v3` baseline | `30,833` | `20,220` | `9,027` | `0` | `62,493` | `9.368` | `1.00×` | `1.00×` |
| `kneser0_noC4` `b_2339` (500 D2) | **`bench_r4`** | **`1,627`** | **`25`** | **`16`** | **`0`** | **`5,475`** | **`2.590`** | **`18.95×`** | **`3.62×`** |
| `kneser0_noC4` `b_2339` (**full**) | **`bench_r4`** | **`258,365`** | **`14,250`** | **`8,650`** | **`0`** | **`541,576`** | **`378.109`** | — (`0` surv) | — |
| `kneser0_noC4` `b_2775` (500 D2) | `e2_v3` baseline | `19,162` | `13,453` | `4,544` | `0` | `37,133` | `5.593` | `1.00×` | `1.00×` |
| `kneser0_noC4` `b_2775` (500 D2) | **`bench_r4`** | **`1,211`** | **`31`** | **`15`** | **`0`** | **`3,795`** | **`1.773`** | **`15.82×`** | **`3.15×`** |
| `star` `b_0544` (full) | `e2_v3` baseline | `200,553` | `132,588` | `62,785` | `212` | `372,182` | `48.235` | `1.00×` | `1.00×` |
| `star` `b_0544` (full) | `bench_r4` (`--corank0-sq`) | `146,572` | `132,588` | `9,005` | `11` | `271,403` | `38.512` | `1.37×` | `1.25×` |
| `star` `b_0544` (full) | **`bench_r4` (all-strata)** | **`24,745`** | **`10,772`** | **`9,005`** | **`0`** | **`54,641`** | **`10.476`** | **`8.10×`** | **`4.60×`** |
| `single_arc` `b_1089` (full) | `e2_v3` baseline | `45,491` | `34,393` | `2,240` | `0` | `71,846` | `8.356` | `1.00×` | `1.00×` |
| `single_arc` `b_1089` (full) | `bench_r4` (`--corank0-sq`) | `43,259` | `34,393` | `8` | `0` | `56,333` | `6.776` | `1.05×` | `1.23×` |
| `single_arc` `b_1089` (full) | **`bench_r4` (all-strata)** | **`8,904`** | **`38`** | **`8`** | **`0`** | **`17,211`** | **`3.314`** | **`5.11×`** | **`2.52×`** |

All runs report `surv = 0`. Note that `bench_r4` is **not** affected by the `GPROJ[t]` overwrite bug of §6 (it completes `expand_node_r4` before recursing). Any promotion to a production `engine2_d1_v4` for Run 2 remains subject to Gate 0 and full calibration parity against `engine1_d1` after Run 1 completes.

---

## 4. Global Rational Class of $M_{sS}$ and $M_{sQ}$ (`scratch/r00_globalclass_20261205/`)

An independent audited investigation (`scratch/r00_globalclass_20261205/REPORT.md`, `shasum -c MANIFEST.sha256` all OK; Nikulin 1979 / Conway–Sloane SPLAG context) established the exact global rational quadratic class of the §8 projectors at $m = 7$:

1. **Exact perfect-square law on `M_sS` (makes cross-pivot checking redundant):** Gluing of primitive sublattices gives $v_2(\operatorname{disc} L_{sS}) = 12$ and $v_7(\operatorname{disc} L_{sS}) = b_S = \operatorname{rank}_{\mathbb{F}_7}(M_{sS})$. Since `r13_of_quotientSystem` (**PROVED (classical)** in `ConwayLattice/R13Bridge.lean`) forces $b_S$ odd ($\le 13$), $15 - b_S$ is even and
   $$\det(M_{sS, P, P}) = 2^{18}\, 7^{15 - b_S}\, u_P^2 \quad \text{is an **exact integer square**}$$
   for every nonzero $15 \times 15$ principal minor (not merely square in its prime-to-14 part). Similarly, $\det(M_{sQ, P, P}) = 2^8\, 7^{15 - b_Q}\, u_P^2$ with $b_Q$ odd (paper argument, **PENDING** in Lean). Cross-pivot checking on depth-4 states killed `0/5` extra states on `b_2267` and `0/88` on `b_2752` (`cross_pivot_b2752.log`).
2. **Resolution of the `b_2267` `5 vs 3` D4 discrepancy (`msS_exact_sq_check.log`, `EXPLORED`):**
   - Of the `1,871` depth-4 states on `b_2267` (`1,838` at rank `(15, 15)`, `26` at `(15, <15)`, `7` at `(<15, 15)`), the `5` surviving prime-to-14 `Corank0_Sq` split as **`3` at rank `(15, 15)`** (matching `r00_globalclass`'s dump) plus **`2` at rank `(15, 14)`** (where `M_sS` has not yet reached rank 15).
   - Enforcing the exact perfect-square law on `M_sS` eliminates **`3 → 0`** rank-`(15, 15)` D4 survivors on `b_2267` (`5 → 2` total) and **`75 → 49`** on `b_2752` (`88 → 59` total).
3. **Corank-1 Hasse–Minkowski rule (`EXPLORED`, single Python implementation):** On the odd side, $V' \cong V_{sS} \perp \langle 7 \rangle^7 \cong 7N$ forces `M_sS` blocks into the fixed rational class `W15` (det $1$, Hasse invariant $-1$ at $\{2, 7\}$). On `b_2267`, Hasse–Minkowski embedding at corank 1 (depth 3) rejects **`55,036 / 55,240`** D3 states (`M_sS` alone: `54,076`; `M_sQ` alone: `46,550`) and **`1,871 / 1,871`** D4 states (node bound $\le 8,925$).
   - **Critical Criterion-4 caveat:** No positive $m = 7$ instance exists at rank $\ge 14$, so a sign error in a Hasse bit would go undetected by positive controls. For any certified search, only the `M_sS` rule may be considered, and **only after** formally proving the `M_sS` Hasse class in Lean 4 (never `M_sQ`, whose $\langle 1 \rangle^{15}$ derivation relies on the unformalized converse `QuotientSystem ⇒ graph`).
4. **Verdict:** No paper obstruction to `r00` or any stratum; constant-factor search improvement only.

---

## 5. Subspace-Arrangement Audit (`scratch/r00_subspace_20261205/`)

An independent audited study (`scratch/r00_subspace_20261205/REPORT.md`) analyzed $f(S) := \dim(V \cap \mathbb{R}^{\mathcal{O}([7] \setminus S)})$ via shorted operators of projectors (Anderson–Trapp, *SIAM J. Appl. Math.* 28, 1975):
- **Single-line rank law (corrects earlier uniform-11 phrasing):** $f_S(\{v\}) = 4$ always ($\operatorname{rank}(M_{sS}|_{\mathcal{O}_v}) = 11$), whereas $f_Q(\{v\}) = 3 + c_v$ where $c_v$ is the number of connected components of $(\text{mates} \cup Q > 0)$ on line $\mathcal{O}_v$, so $\operatorname{rank}(M_{sQ}|_{\mathcal{O}_v}) = 12 - c_v$. On `kneser0` blocks $c_v = 1$ always (rank $11$), while on `star` and `single_arc` blocks **`178 / 2,267`** have $c_0 \in \{2, 3\}$ (`star`: `92 × (4+8)`, `6 × (4+4+4)`; `single_arc`: `76 × (4+8)`, `4 × (4+4+4)` in `s04_line0_blocks.out`), giving `M_sQ` line rank $10$ or $9$.
- **Four-line vanishing:** $f(S) = 0$ for all $|S| \ge 4$ on any `QuotientSystem` (elementary paper proof, no pruning value since it requires 4 full lines).
- **Dead ends:** $f(S)$ for $|S| \in \{2, 3\}$ is unforced (**PENDING**); Möbius / exact-support counts yield no $\mathbb{Q}$-contradiction (dead end); no new pruning cuts and no paper obstruction to `r00`.

---

## 6. Forensic Retraction of Earlier $3K_2$ Partner-Cycle Claims (`AGENTS.md` §3)

Prior claims that non-§8 `CD08 + L3–L5` (or `+ Corank0_Sq`) yielded `0` 18-orbit survivors across 14 `kneser0_noC4` blocks in 8s (`scratch/r00_round3_20261204/check_3k2_on_438.cpp`, `ROUND3_REPORT.md` §3.1) or across 62 blocks in 30s (initial Round 4 `check_3k2_r4.log`, now discarded):

> **‘The claim is false according to the current state of the repository.’**

- **Root cause:** Confirmed by code reading (`check_3k2_on_438.cpp` lines 141/163; initial `check_3k2_r4.cpp` lines 233/264): `bool prep[4]` was local to `dfs6`, while `prepare_parent_proj(*GPROJ[t], ...)` mutated global `GPROJ[0..3]`. Recursing to `dfs6(st, step + 1)` inside the sibling loop overwrote `GPROJ[t]` and corrupted subsequent sibling checks. Evidence in `scratch/r00_subspace_20261205/buggy_runs/`: the unfixed 4-projector run explored *more* nodes than 2 projectors (`348,699` vs `298,653`, greater on `435/438` blocks), which is impossible for a sound filter.
- **Verified unaffected code:** `engine2_d1_v3.cpp` (`dfs_fixed`), `bench_r3.cpp`, and `bench_r4.cpp` finish collecting `accepted` rows before recursing and are **not** affected.
- **Fixed $3K_2$ status:** Under fixed PSD-only checks (`r00_subspace_20261205/s06_3k2_survivors_fixed_partial.out`), 18-orbit survivors exist on core block 1. Under fixed rank-capped `CD08 + L3–L5 + Corank0_Sq` (`scratch/r00_round4_20261205/check_3k2_r4_fixed.log`), even cycle 1 of block 1 does not complete in 30s (`completed=0/438`, `cycles=1`, `nodes=56,320`, `timeout=1` at `30.115s`), matching `r00_subspace_20261205/b3_mode2_core.log` (>15 min unfinished on block 1). Exclusion of $3K_2$ partner 3-cycles remains **PENDING**.
- **Type I base census (unaffected by the bug):** `typeI_forces_kneser_sys` (**PROVED (choice-free)** in `Round3MinorSquare.lean`) explains `2,376 / 2,808` mate-zero bases across the 363 control involutions (the remaining `432` have both common $Q_1$-neighbours in $K$-bases); in $\mathcal{C}_{\mathrm{core}}$, `24 / 27` canonical 6-orbit $3K_2$ classes contain Type I bases.

---

## 7. References (Classical Background)

*(Verify exact subsection numbers against printed editions before manuscript submission.)*
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (Chapter 0: Cauchy–Binet formula and Sylvester's determinant identity).
- F. R. Gantmacher, *The Theory of Matrices*, Vol. 1 (Chapter II: Sylvester's determinant identity).
- W. N. Anderson Jr. and G. E. Trapp, *Shorted operators II*, SIAM J. Appl. Math. 28 (1975), 60–71.
- V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Izv. Akad. Nauk SSSR Ser. Mat. 43 (1979), 111–177 (primitive sublattices and discriminant groups).
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (SPLAG), Springer.
