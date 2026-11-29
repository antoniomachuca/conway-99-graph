# Note 79 — Batch 5 (Dirs 17–20) on `r00` ($K = \emptyset$) and `hZ2` (2026-11-29)

- **Branch / HEAD:** `feat/aut-trivial-reduction` (`1525a71`)
- **Status of `hZ2` (`NoInvolutionOneFixed`):** **PENDING**
- **Status of `r00` ($K = \emptyset$):** **PENDING**
- **Status of $\gamma = 0$ and of $\gamma \ge 1$:** **PENDING**
- **Borcherds:** this batch does not use Borcherds' 156 rank-24 lattices, and it does not use `proofs/borcherds_lattices/audit_report.md` (that file remains discredited; see Note 78 §4).
- **Ledger:** `scratch/r00_batch5_20261129/audit/AUDIT_LEDGER.md` (Passes #7–#10, 4/4 PASS) and the four `REPORT.md` files. Python, C++, and SDP runs cited below are **EXPLORED**.

`Conway.lean` does not import `Z2TTSGrid`, `Z2ApexCycle`, or `Z2MateBase`. The four modules below follow that convention: each is a member of the `Conway` library and is built by name (`lake build Conway.Z2Mod7Frame`, and likewise for the other three). `Conway.lean` was not edited.

---

## 1. Executive Summary

Batch 5 tested four Borcherds-free directions on the $m = 7$ quotient of a flip84-invariant Conway residual. All four passed the forensic ledger. None of them refutes `r00` or `hZ2`.

What was proved, and integrated in this note, is structural:

- Dir 19 gives choice-free identities for $M_{sS} = S(S-3I)$, the mod-7 Schur form of the rank-22 frame, and $126 - \sum S \equiv 2 \pmod 8$.
- Dir 18 gives the choice-free dual minimum $\|w\|_2^2 \ge 8$ on $\Lambda_{15}^*$ and the mod-2 rank of $M_{sQ}$.
- Dir 20 excludes every $K_{1,3}$ partner cycle on a `QuotientSystem`.
- Dir 17 records the grid-free incidence lemmas on `ConwayAdj`, six of them classical.

The rank rule `R13` and the Legendre refinement `R13+Leg` are a paper reduction. The Lean pieces and the two cited theorems are separated in §4. The Knuth sizes that use those rules are single-implementation estimates (**EXPLORED**). They are not a certificate that `r00` is empty.

---

## 2. Strict Five-State Taxonomy (Dirs 17–20)

| Direction | Claim | State |
|---|---|---|
| **Dir 17** | 7 grid/prism lemmas on `ConwayAdj` (`no_line_int_int_e0` has no axioms; the other six are `[propext, Quot.sound]`) | **PROVED (choice-free)** |
| **Dir 17** | 6 lemmas on `ConwayAdj (block_A X)` or on the $\sigma \le 3$ count (`[propext, Classical.choice, Quot.sound]`) | **PROVED (classical)** |
| **Dir 17** | $\sigma = 3$ survives a 16-vertex spectral check (1/154); 4-line Flag SDP stays feasible for $b \in [0, 1039.5]$; grid-closing order fires 0 times | **EXPLORED** |
| **Dir 18** | 18 theorems on `QuotientSystem`, each `[propext, Quot.sound]`, including $\|w\|_2^2 \ge 8$ and the mate-even all-Kneser bound $\|w\|_2^2 \ge 12$ | **PROVED (choice-free)** |
| **Dir 18** | 363/363 Gate 0, dim-15/16 genus table, Gegenbauer sums, 3-point Bachoc–Vallentin SDP ($N_{\mathrm{BV}} \le 126$ on $S^{14}$) | **EXPLORED** |
| **Dir 19** | 65 theorems on `QuotientSystem`: 7 with no axioms, 17 with `[propext]`, 41 with `[propext, Quot.sound]` | **PROVED (choice-free)** |
| **Dir 19** | `R13` / `R13+Leg` as a search cut, and the Knuth sizes (`r00`, `r01`, `r02`) | paper reduction (§4) + **EXPLORED** sizes. Not a Lean theorem and not **COMPUTATIONALLY VERIFIED** |
| **Dir 20** | 9 theorems on `QuotientSystem`, each `[propext, Quot.sound]`, including `no_K13_partner_cycle_sys` | **PROVED (choice-free)** |
| **Dir 20** | `K3` Track II (4,411/4,411 roots, 0 survivors, 306,114 nodes, one C++ engine); `P4` and full-`r00` Knuth sizes | **EXPLORED** |
| **`r00`, `hZ2`, $\gamma = 0$, $\gamma \ge 1$** | nonexistence | **PENDING** |

Reported Lean count: $65 + 18 + 9 + 13 = 105$ theorems in the `#print axioms` blocks ($99$ choice-free, $6$ classical). Auxiliary lemmas inside the files are not part of that count.

---

## 3. Integrated Modules and Exact Axiom Sets

Final commands, one target at a time, after `pgrep` showed no `lake` or `lean` binary. Full transcript: `scratch/r00_engine_20261129/track_a_lean_verify.log`. Each final `lake build` and each `lake env lean -M1536 -j1` exited 0. A static scan of `\b(sorry|admit|axiom|native_decide)\b` finds those tokens only in comments. Replay of older imports during `lake build` still prints pre-existing warnings in other files (`SquareZeroTrace`, `Z84Subconstituent`, and others). None of those warnings is in the four new files.

`Conway/Z2BlockUnion3.lean` did not build on the first attempt. `omit` shortens a declaration's argument list, and the original call sites still passed the dropped hypotheses. After those call sites were updated, three further declarations (`quad_Q_block`, `uG_norm`, `uS_zero`) only mentioned the dropped hypotheses in order to pass them on, so they were omitted as well. The successful build is the one after that edit. The nine reported theorems are unchanged in statement.

| Module | Source | Reported theorems | `#print axioms` |
|---|---|---|---|
| `Conway/Z2Mod7Frame.lean` | Dir 19 | 65, namespace `Matrix99.Z2Mod7Frame` | 7 none (`two_mul_two`, `padU_cast`, `padU_last`, `eLast_last`, `eLast_cast`, `eCast_self`, `oddity_N_rank_le_13`); 17 `[propext]`; 41 `[propext, Quot.sound]`. In particular `MsS_eq_S_mul_Sm`, `Mp_schur_inr_inr_dvd`, `char_norm_sys_mod8_cf`, `oddity_r_le_13` are `[propext, Quot.sound]`. |
| `Conway/Z2EvenFrame.lean` | Dir 18 | 18, namespace `Matrix99.Z2EvenFrame` | all 18 `[propext, Quot.sound]`, including `MsQ_dual_min_ge_8`, `MsQ_mate_even_all_kneser_min_ge_12`, `mate_odd_ZB_Gd`, `MsQ_mod2_indep_Q`. `eRow` is an auxiliary lemma and is not one of the 18 lines; `MsQ_line_sum_zero`, which uses it, is `[propext, Quot.sound]`. |
| `Conway/Z2BlockUnion3.lean` | Dir 20 | 9, namespace `Matrix99.Z2BlockUnion3` | all 9 `[propext, Quot.sound]`: `MsQ_null_of_quad_zero`, `block_quad_zero`, `block_law_sys`, `no_block_union3_sys`, `no_K13_partner_cycle_sys`, `K3_partner_cycle_structure`, `MsS_eq_S_sq_sub_3S`, `line_ker_MsS`, `single_arc_summary`. |
| `Conway/Z2GridFree.lean` | Dir 17 | 13, namespace `Matrix99.Z2GridFree` | **Choice-free (7):** `no_line_int_int_e0` has no axioms; `prism_triangle_align`, `prism_triangle_is_grid`, `prism_intersecting_line_unique_edge`, `frame_row_col_prism_intersect`, `grid_inter_nonadj_mem`, `grid_kernel_weight6` are `[propext, Quot.sound]`. **Classical (6):** `r00_grid_avoids_root`, `r00_grid_unique_foot`, `r00_grid_disjoint_tau0`, `r00_grid_far_distinct_orbits`, `kernel_support_ge_six`, `gamma0_sigma_le_three_bound` are `[propext, Classical.choice, Quot.sound]`. |

`Order2Frame.Mp_sys_sq`, `frame_gram_sys`, `dual_eq_eig_sys`, and `char_norm_sys_mod8` stay **PROVED (classical)**, `[propext, Classical.choice, Quot.sound]`, as recorded in Note 78. They were not rebuilt for this note. `Z2Mod7Frame.char_norm_sys_mod8_cf` is the choice-free form of the same congruence $126 - \sum S \equiv 2 \pmod 8$ on `QuotientSystem`.

---

## 4. Derivation of `R13` and `R13+Leg`

This section is the reduction used as a search cut. It is not a Lean theorem. Two links are citations.

Let $(Q, S)$ be any `QuotientSystem` at $m = 7$ (so the argument covers every flip84-invariant residual, whether or not $K = \emptyset$). Write

$$
M' = \begin{pmatrix} 4 I_7 & -g \\ -g^\top & 3I_{42} - S \end{pmatrix},
\qquad
M_{sS} = 12I - G - 4S.
$$

**Step A (choice-free).** `Z2Mod7Frame.MsS_eq_S_mul_Sm`: $M_{sS} = S(S-3I)$ over $\mathbb{Z}$. Axioms `[propext, Quot.sound]`.

**Step B (choice-free).** `Mp_schur_inl_inl` and `Mp_schur_inr_inr_dvd` (and the two off-block divisibility lemmas): for the unimodular block matrix $U$ used in the file,

$$
U M' U^\top \equiv \begin{pmatrix} 4 I_7 & 0 \\ 0 & 2 M_{sS} \end{pmatrix} \pmod 7.
$$

Since $4 \cdot 2 = 8 \equiv 1 \pmod 7$, one has $2 \equiv 4^{-1}$ and $2 M_{sS} \equiv 4^{-1} M_{sS}$ over $\mathbb{F}_7$. The block $4 I_7$ is invertible, so

$$
\operatorname{rank}_{\mathbb{F}_7}(M') = 7 + \operatorname{rank}_{\mathbb{F}_7}(M_{sS}).
$$

The entrywise congruence is the Lean lemma. The rank count is linear algebra over a field from that congruence; it is not a separate declaration.

**Step C (classical).** `Order2Frame.Mp_sys_sq`, `frame_gram_sys`, and `dual_eq_eig_sys`: $M'^2 = 7 M'$, the Gram of the image satisfies $B(M'e_a, M'e_b) = M'_{ab}$, and $N = \operatorname{im}_{\mathbb{Z}}(M')$ is positive definite of rank 22 with $N^* = L = \ker_{\mathbb{Z}}(M' - 7I)$ and $7L \subseteq N \subseteq L$. Hence $N^*/N \cong (\mathbb{Z}/7\mathbb{Z})^{k_N}$ with

$$
k_N = 22 - \operatorname{rank}_{\mathbb{F}_7}(M') = 15 - \operatorname{rank}_{\mathbb{F}_7}(M_{sS}),
\qquad
\det(N, B) = [N^* : N] = +7^{k_N}.
$$

Axioms of those three theorems: `[propext, Classical.choice, Quot.sound]` (Note 78). The sign of the determinant is the sign of the index, not a second choice.

**Step D (choice-free).** `char_norm_sys_mod8_cf`: the characteristic vector $w = M' v_0$, $v_0 = (0^7, 1^{42})$, has $B(w, w) = 126 - \sum S \equiv 2 \pmod 8$. Axioms `[propext, Quot.sound]`.

**Step E (cited).** Two theorems are not in the repository.

1. van der Blij: an odd unimodular lattice has oddity $\equiv B(w, w) \pmod 8$ for a characteristic vector $w$. Here $\det(N)$ is odd, so $N \otimes \mathbb{Z}_2$ is odd unimodular, and the oddity is $\equiv 2 \pmod 8$.
2. Conway–Sloane oddity, SPLAG Chapter 15 §7: signature plus the sum of $p$-excesses is $\equiv$ oddity $\pmod 8$. The signature is $+22$. At $p \ne 7$ the lattice is unimodular, so the excess is 0. At $p = 7$ the Jordan splitting is

$$
N \otimes \mathbb{Z}_7 \cong 1^{\varepsilon_0 (22 - k_N)} \oplus 7^{\varepsilon_1 k_N},
$$

with $7$-excess $0$ if $k_N = 0$ and $6 k_N + 4[\varepsilon_1 = -1] \pmod 8$ if $k_N > 0$. Here $\varepsilon_1$ is the sign of the $7$-scaled block. The ledger's $\varepsilon_7$ is this same excess sign: the Boolean `eps` of `oddity_r_le_13` is `true` when the added term is $0$, i.e. when $\varepsilon_7 = \varepsilon_1 = +1$.

**Step F (the square-class equality).** $\det(N) = +7^{k_N}$ means that, after cancelling $7^{k_N}$, the product of the two unit Gram determinants is a square in $\mathbb{Z}_7^\times$. Their Legendre symbols therefore agree: $\varepsilon_0 = \varepsilon_1$. With $\varepsilon_7$ the name of the excess sign, this is the equality $\varepsilon_1 = \varepsilon_7$. It is not a Lean theorem. It is the determinant arithmetic in Dir 19, `STEP_2.md` §1.2, under the Jordan shape from the cited genus theory.

**Step G (choice-free arithmetic, given the cited formula).** `oddity_N_rank_le_13` (no axioms) and `oddity_r_le_13` (`[propext, Quot.sound]`) check every $k_N \in \{0,\ldots,15\}$:

$$
\big(22 + 6 k_N + (0 \text{ if } \varepsilon_1 = +1 \text{ else } 4)\big) \equiv 2 \pmod 8
$$

(with the $k_N = 0$ case equal to $22$, not to that linear form). The solutions are exactly the even $k_N \in \{2, 4, \ldots, 14\}$, and $\varepsilon_1 = +1$ if and only if $k_N \equiv 2 \pmod 4$. Therefore

$$
r := \operatorname{rank}_{\mathbb{F}_7}(M_{sS}) = 15 - k_N \in \{1, 3, 5, 7, 9, 11, 13\}.
$$

That is **Rule `R13`**: every principal submatrix satisfies $\operatorname{rank}_{\mathbb{F}_7}(M_{sS}|_I) \le 13$, because the whole matrix does. In particular $r = 15$ ($k_N = 0$) is excluded: $22 \equiv 6 \not\equiv 2 \pmod 8$.

**Step H (`R13+Leg` at rank 13).** If some principal submatrix already has rank 13, then $r = 13$ and $k_N = 2$, so Step G forces $\varepsilon_1 = +1$. Step F has already set that sign equal to $\varepsilon_0$ and to the ledger's $\varepsilon_7$.

For a nonsingular $13 \times 13$ principal submatrix $P$, the principal submatrix of $U M' U^\top$ on the seven line coordinates together with $P$ has determinant

$$
4^{7} \cdot 2^{13} \cdot \det(M_{sS}|_P) = 4^{7} \cdot (4^{-1})^{13} \cdot \det(M_{sS}|_P) = 4^{7-13} \cdot \det(M_{sS}|_P) = 4^{-6} \cdot \det(M_{sS}|_P)
$$

in $\mathbb{F}_7$. And $4^{-6} \equiv 2^{6} = 64 \equiv 1 \pmod 7$. The Schur factor is a square (in fact it is $1$), so

$$
\det_{\mathbb{F}_7}(M_{sS}|_P) \in \{1, 2, 4\},
$$

the quadratic residues modulo 7. The same square class is independent of which nonsingular $13 \times 13$ pivot set is chosen, because every such minor represents the nondegenerate form on $\mathbb{F}_7^{42} / \ker M_{sS}$. That is **Rule `R13+Leg`**.

The factor $4^{7} \cdot 2^{13} = 2^{27}$ is the same residue: the multiplicative order of $2$ modulo $7$ is $3$, and $27 \equiv 0 \pmod 3$, so $2^{27} \equiv 1$. Dir 19's report writes the factor as $4^7 \cdot 2^r$; the form $4^{7-13} = 4^{-6}$ is the same computation at $r = 13$.

What is not claimed: `R13` and `R13+Leg` are not **PROVED**, because van der Blij and the Conway–Sloane oddity formula are cited. The searches that prune with them remain **EXPLORED**.

---

## 5. Closed Dead Ends (Do Not Repeat)

| Dead end | Why it stops | State of the check |
|---|---|---|
| $\sigma$ even off the anchor, or $\sigma \le 2$ | $\Gamma_3$ has 2,592 frames with $\sigma = 1$; $\Gamma_4$ has 3,888. One of 154 $(\lambda \le 1, \mu \le 2)$ 16-vertex completions with $\sigma = 3$ has $P_{-4} \succeq 0$ and $P_3 \succeq 0$ | **EXPLORED** |
| 4-line Flag SDP at $m = 7$, $\gamma = 0$ | Feasible for every $b \in [0, 1039.5]$; equality residual $8.94 \times 10^{-14}$. The same SDP does refute `Paley(9)` with grids forbidden | **EXPLORED** |
| Grid-closing orbit order (Note 74 §5) | 0 `no_grid` fires on $5{,}268 + 4{,}043$ children; the tree grows | **EXPLORED** |
| Dim-15/16 unimodular gluing on $\Lambda_{15}$ | $(A_{15}, 4)$ is the unique odd $\min \ge 2$ lattice in dim 15; a norm-1 vector would be $\|u\|_2^2 = 14$, which $\|w\|_2^2 \ge 8$ does not forbid. $M_{sQ} \equiv 1 - M_q \pmod 2$ has $\mathbb{F}_2$-rank 7 | mod-2 and $\|w\|_2^2 \ge 8$ are **PROVED (choice-free)**; the genus table is **EXPLORED** |
| 3-point Bachoc–Vallentin SDP on $S^{14}$ | $N_{\mathrm{BV}} \le 126$, and the pinned $N = 42$ distributions stay feasible | **EXPLORED** |
| $r_7(Q) \le 14$, or a nondegenerate mod-49 Bockstein | $k_+ = 7 + r_7(Q)$ even forces $r_7(Q)$ odd, so $15$ is allowed. The radical of $\beta_7$ has dimension $20 - r_7(Q)$ | parity correction is part of the Dir 19 audit; the Bockstein rank is **PROVED (choice-free)** as `TQ_bockstein_rad` |
| Even-side rank of $M_{sQ}$ as a cut past orbit 16 | $\operatorname{rank}_{\mathbb{F}_7}(M_{sQ}) \le 15$ does not move CD08's 16-orbit wall | **EXPLORED** census |
| $K_{1,3}$ partner cycles | `no_K13_partner_cycle_sys` | **PROVED (choice-free)** |
| Track I (Lean rules only) as a compressor of full `r00` | The estimate stays $5.04 \times 10^{13}$. `bu3` removes 55 of 2,903 root classes | **EXPLORED** |

Mate-odd vectors are not an obstruction: `mate_odd_ZB_Gd` gives $Z_B d = -8d$ and $G_d d = +14d$, which is compatible with `Z2MateBase.m7_d4_ge`.

---

## 6. Next Computational Roadmap

These are sizes from the Batch 5 logs. They are **EXPLORED**. Different scripts do not return one common `r00` figure; both figures are recorded.

| Target | Estimate in the logs | What is not done |
|---|---|---|
| **`r02`** | Dir 19: baseline $6.22 \times 10^{10}$ to $3.49 \times 10^{7}$ under `R13+Leg` and `sym_d0 = 1` ($1{,}780\times$) | No DRAT, no second engine, no exhaustion |
| **$\gamma \ge 1$** | Dir 17, all 974 classes, 5 walks each: $2.804 \times 10^{9}$ to $3.489 \times 10^{8} \pm 2.86 \times 10^{7}$ ($8.0\times$) | No exhaustion. $\gamma = 0$ is a separate branch |
| **`K3`** | Track II: 4,411/4,411 roots, 0 survivors, 306,114 nodes, one C++ thread, 385.3 s. Track I estimate $9.49 \times 10^{7}$ | One engine. Not **COMPUTATIONALLY VERIFIED** (criterion 2 fails). Track I not run |
| **`P4`** | Track II, 14-orbit: $8.73 \times 10^{6} \pm 6.88 \times 10^{5}$ | Not exhausted |
| **`r00`** | Dir 20 Track II: $1.11 \times 10^{11} \pm 2.14 \times 10^{10}$ ($278\times$ against $3.09 \times 10^{13}$). Dir 19 with triangle order and `R13+Leg`: $6.45 \times 10^{10}$ ($512\times$ against $3.30 \times 10^{13}$). Dir 17 unseeded: $6.04 \times 10^{10} \pm 1.46 \times 10^{10}$ | No exhaustion. The three numbers are three estimators |

`r01` is in the same Dir 19 log ($1.15 \times 10^{12}$ to $2.37 \times 10^{9}$ under `R13+Leg` and `sym_d0 = 0`, $485\times$) and is likewise **EXPLORED**. `hZ2` still requires the $K \ne \emptyset$ side as well: `NoKEdge` remains **COMPUTATIONALLY VERIFIED** (Note 77), not **PROVED**.
