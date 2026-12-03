# Note 80 — Audited Criterion 3 reduction for `r00` ($K = \emptyset$) (2026-12-02)

- **Branch:** `feat/aut-trivial-reduction`. This note did not run `lake` or `lean`. Axiom lines below are the last `#print axioms` records in `scratch/r00_engine_20261129/track_a_lean_verify.log`, or the status header of the cited file when that log has no line for the theorem.
- **`r00` ($K = \emptyset$):** **PENDING**
- **`hZ2` (`NoInvolutionOneFixed`):** **PENDING**
- **C++ searches so far:** **EXPLORED**. Phase 7 Gate 0 and the bit-for-bit suites in `scratch/r00_engine_20261129/phase7_d1_engine/REPORT.md` are **EXPLORED**. `data/r00_cal24_bids.txt` is a 24-line bid list. No solver log for those 24 bids is in `phase7_d1_engine/`. The local Run 1 directory `runs/mac_run1_e1_d1/` contains `overnight.out` of length 0 and `overnight.err` recording that `run_mac_overnight.py` could not be opened (`Operation not permitted`, 2026-12-01). That directory is not a transcript of an exhaustion.
- **Borcherds:** this note uses no Borcherds lattice. `proofs/borcherds_lattices/audit_report.md` stays discredited (Note 78 §4).
- **What is PROVED:** only the Lean theorems named below, with the axiom set written next to the name. Following the initial drafting of this note, three formalization waves closed all mathematical derivations of §2–§3 in Lean 4: (i) the algebraic/finite-field cores of the $\mathbb{Z}_7$-isometry (`V4Schur_block`, `W_isometry_mod343`), the mod-49/343 criteria (`anisotropic_qr7`, `leg49_minor_qr7`, `val7_odd_mod343`, `mod49_invariance_step`), and the `hier` tier classification (`hasStar_iff`, `hasK1_iff`, `hasC4_iff`, `exists_min_lineTier`, `hier_consequences_of_min`) were formalized as **PROVED (choice-free)** in `Conway/Z2D1Reduction.lean` (28 exported theorems, verified 2026-12-02, 0 `sorryAx`, 0 `Classical.choice`); (ii) the `L3–L5` search cuts (`l3_partialSo`, `l4_edgeSupply`, `l5_pairSupply`, `l3_x/w`, `l4_x/w`, `l5_xw/ww`), the signed line-0 symmetry action (`SignedSym.act_preserves`, `SignedSym.kEmpty_act`, `SignedSym.lineTier_act`, `exists_line0_min`), and the depth-0/depth-1 `reduce_by` orbit lemmas (`d0_reduce`, `d1_reduce`, `d01_chain`) were formalized as **PROVED (choice-free)** in `Conway/Z2R00CombCuts.lean` (112 exported theorems, verified 2026-12-03 with `lake env lean -M1536 -j1 Conway/Z2R00CombCuts.lean`, 0 `sorryAx`, 0 `Classical.choice`); and (iii) on 2026-12-03, the complete 7-adic chain `M1–M9` — exact sign of $G(1,4m)$, orthogonal even sublattices, Milgram's formula, van der Blij's theorem, `R13`, `R13+Leg`, `Leg49`, `Rank2_49`, unconditional `Val7_Odd` (including diagonal/degenerate pairs and all even powers $7^{2k} \to 7^{2k+1}$), and $r = 12$ $O(49)$ invariance — was formalized unconditionally on `QuotientSystem Q S` as **PROVED (classical)** in `ConwayLattice/ConwayLattice/{QuadraticGaussSumSign,EvenOrthSublattice,DiscriminantGroupMilgram,VanDerBlij,R13Oddity,R13QuadSumF7,R13Bridge,R13Downstream,R13}.lean` (166/166 public declarations independently audited `PASS` from scratch in `scratch/trackA_m9_promote_20261203/audit/AUDIT_REPORT.md`; see Note 81). The match to C++ code (including the Hensel inversion loop and the non-`l345` filter soundness `hcov`, `hch`) stays outside Lean.

`AGENTS.md` §2, Criterion 3, asks for an audited derivation of every pruning rule and symmetry cut, and for input catalogs regenerated from `ConwayAdj` / `QuotientSystem` and matched. This note is that derivation for the `D1` cuts on `r00`. It does not make `r00` **COMPUTATIONALLY VERIFIED**.

---

## 1. Strict Five-State Taxonomy

| Component | State | Where it is pinned |
|---|---|---|
| `QuotientSystem` and `quotient_forward` | **PROVED (choice-free)**, `[propext, Quot.sound]` | `Conway/Z2Quotient.lean` |
| `noInvolution_of_noQuotient` (hZ2 if no quotient system exists; converse not proved) | **PROVED (choice-free)**, `[propext, Quot.sound]` | same file |
| CD08 idempotents `idem_sS`, `idem_rS`, `idem_sQ`, `idem_rQ`, `rank_contra`, `no_sys_of_rank_sS` | **PROVED (choice-free)**, `[propext, Quot.sound]` | `Conway/Z2CD08.lean`, log lines cited in §3 |
| `Z2CD08.L3`, `Z2CD08.L4` | declared in that file; **not** in its `#print axioms` block. These two lemmas are trace identities for an idempotent. They are not the search cuts called `L3–L5` | §3 |
| `bu3` = `no_block_union3_sys` | **PROVED (choice-free)**, `[propext, Quot.sound]` on the last print in the verify log. Earlier prints in the same log, from the failed first build, include `sorryAx` | `Conway/Z2BlockUnion3.lean` |
| `no_K13_partner_cycle_sys`, `single_arc_summary` | **PROVED (choice-free)**, `[propext, Quot.sound]` (last print) | same file |
| `A3` on `ConwayAdj` | **PROVED (choice-free)**. `apex_partner_avoids` and `index_exclusive`: no axioms. `conway_apex_partner_avoids`: `[propext, Quot.sound]` | `Conway/Z2ApexCycle.lean` |
| `SingleArc`, `arc_partner`, `BaseAB.a1_star_cross`, `a1_two_star` | **PROVED (choice-free)**, `[propext, Quot.sound]` | `Conway/Z2SingleArc.lean`, `Conway/Z2BaseAB.lean` |
| `MsS_eq_S_mul_Sm`, `MsS_mul_g_zero`, `Mp_schur_inr_inr_dvd`, `char_norm_sys_mod8_cf`, `oddity_r_le_13`, `symm_border_rank_jump_inv` | **PROVED (choice-free)**, `[propext, Quot.sound]` | `Conway/Z2Mod7Frame.lean` |
| `oddity_N_rank_le_13` | **PROVED (choice-free)**, no axioms | same file |
| `G_diag`, `S_diag_zero` | **PROVED (choice-free)**. `G_diag`: `[propext, Quot.sound]`. `S_diag_zero`: `[propext]` | `Conway/Z2QuotientSpectrum.lean` |
| `Order2Frame.Mp_sys_sq`, `frame_gram_sys`, `dual_eq_eig_sys`, `char_norm_sys_mod8` | file header: **PROVED (classical)**, `[propext, Classical.choice, Quot.sound]`. Not re-printed for this note | `ConwayLattice/ConwayLattice/Order2Frame.lean`; Note 79 §3 |
| `R13` and `R13+Leg` | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) unconditionally on `QuotientSystem Q S` via formalized Milgram + van der Blij (zero paper citations, zero Borcherds lattices): `r13_of_quotientSystem`, `r13_disc_det_qr7`, `r13_minor14_det_zero`, `exists_unimodular_block_qr7`, `r13_leg_pivot_qr7` | `ConwayLattice/ConwayLattice/{R13Bridge,R13Downstream}.lean`; Note 81 |
| `Leg49`, `Rank2_49`, unconditional `Val7_Odd`, and $r = 12$ $O(49)$ invariance | **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) unconditionally on `QuotientSystem Q S` (cleared-denominator Schur complement over $\mathbb{Z}$, bypassing $\mathbb{Z}_7$ Jordan splitting): `exists_anisotropic_gram2_factorization`, `leg49_schur_det_qr7`, `r13_rank2_49_*`, `r13_schur_val7_odd_{diag,pair,linear,pow}`, `r12_{schur_mod49_invariance,leg49_schur_det_qr7,rank2_49_minor3_zero_mod7,submatrix_*}`. Finite-ring/algebraic cores (`V4Schur_block`, `W_isometry_mod343`, `anisotropic_qr7`, `leg49_minor_qr7`, `val7_odd_mod343`, `mod49_invariance_step`) remain **PROVED (choice-free)** (`[propext, Quot.sound]` / `[propext]` / none). C++ Hensel correspondence stays **EXPLORED** | `ConwayLattice/ConwayLattice/R13Downstream.lean`; `Conway/Z2D1Reduction.lean`; Note 81 |
| Search cuts `L3–L5` (partial `(So)`, edge supply, pair supply) | **PROVED (choice-free)** (`[propext, Quot.sound]`) directly from `QuotientSystem` (`l3_partialSo`, `l4_edgeSupply`, `l5_pairSupply`, `l3_x/w`, `l4_x/w`, `l5_xw/ww`). C++ correspondence is a code reading; engines stay **EXPLORED** | §3; `Conway/Z2R00CombCuts.lean`; `engine1_d1.cpp` `l345_extend` |
| `hier` (`star < single_arc < kneser0_C4 < kneser0_noC4`) | tier equivalences, minimum-tier existence, and signed relabelling putting minimal tier on line 0 (`hasStar_iff`, `hasK1_iff`, `hasC4_iff`, `exists_min_lineTier`, `hier_consequences_of_min`, `exists_line0_min`) **PROVED (choice-free)** (`[propext, Quot.sound]` / none). The Track B3 prototype at `depth02_cuts/code/step3_final_benchmark_and_audit.py` lines 585–587 is unsound. Both C++ engines use the repaired rule | §3; `Conway/Z2D1Reduction.lean`; `Conway/Z2R00CombCuts.lean` |
| `sym_max_d0`, `sym_d1`, `reduce_by` | signed action invariance and depth-0/depth-1 orbit lemmas (`SignedSym.act_preserves`, `mkSym`, `sym_unique`, `mkSym_line0`, `d0_reduce`, `d1_reduce`, `d01_chain`) **PROVED (choice-free)** (`[propext, Quot.sound]` / `[propext]`) conditional on C++ hypotheses `hcov`/`hch` | §3; `Conway/Z2R00CombCuts.lean`; `PHASE7_SPEC.md` §3.3 |
| Clean-room catalog `2,848/2,848` | **EXPLORED** computation. One C++ translation unit, log `regen_r00_cleanroom.log`, matched to `data/r00_all_2848.txt`. The closed form $42{,}903{,}835$ was recomputed in this audit; the enumeration was not | §4 |
| Controls `80/80` | **EXPLORED**. `controls_v2_e1.log`, `controls_v2_e1_v2.log`, and `controls_v2_e2.log` each end `CONTROLS_PASS 80 80`. `val7_rk12_v7_2_must_pass` is `PASS` on Engine 1 and Engine 2 | `controls_suite_v2.txt` line 4247 |
| `cal24`, local Run 1 | no exhaustion transcript on disk in this workspace. `r00` stays **PENDING** | header |
| Nonexistence of `r00` and of `hZ2` | **PENDING** | — |

---

## 2. The 7-adic Schur cuts

Let $(Q, S)$ be a `QuotientSystem` at $m = 7$. Write $g$ for the $7 \times 42$ sign matrix of `Conway/Z2Quotient.lean` (`g i o` is $\pm 1$ on the two edges of orbit $o$ and $0$ otherwise), $G = g^\top g$, and

$$
M' = \begin{pmatrix} 4 I_7 & -g \\ -g^\top & 3 I_{42} - S \end{pmatrix},
\qquad
M_{sS} = 12 I_{42} - G - 4 S.
$$

### 2.1. Exact $\mathbb{Z}_7$-isometry

`Z2Mod7Frame.MsS_eq_S_mul_Sm` gives $M_{sS} = S(S - 3I)$ over $\mathbb{Z}$. Axioms `[propext, Quot.sound]`. The same file's `Mp_schur_inr_inr` expands the integral block matrix $U$ of Note 79 §4:

$$
(U M' U^\top)_{BB} = 2 M_{sS} + 7(2G - 3I + S).
$$

The second summand is divisible by $7$ and is not divisible by $49$ in general. That is the $O(7)$ shift. It is an equality over $\mathbb{Z}$ only modulo $7$.

Over $\mathbb{Z}_7$ the situation is different, because $2$ and $4$ are units. The residue $4 \cdot 2 = 8 \equiv 1 \pmod 7$, and $f(x) = 4x - 1$ has derivative $4 \not\equiv 0 \pmod 7$, so Hensel lifts the inverse of $4$ to $\mathbb{Z}_7$. The inverse of $2$ lifts the same way. Define

$$
V = \begin{pmatrix} I_7 & 0 \\ \tfrac14 g^\top & I_{42} \end{pmatrix},
\qquad
D = \begin{pmatrix} \tfrac12 I_7 & 0 \\ 0 & 2 I_{42} \end{pmatrix},
\qquad
W = D V.
$$

Both $V$ and $D$ lie in $\mathrm{GL}_{49}(\mathbb{Z}_7)$, so $W$ does. Block multiplication over $\mathbb{Q}$, using $g g^\top = 12 I_7$ and $G = g^\top g$:

$$
V M' = \begin{pmatrix} 4 I_7 & -g \\ 0 & 3I_{42} - S - \tfrac14 G \end{pmatrix},
$$

$$
V M' V^\top = \begin{pmatrix} 4 I_7 & 0 \\ 0 & \tfrac14 M_{sS} \end{pmatrix},
$$

because $\tfrac14 M_{sS} = 3I - S - \tfrac14 G$. Conjugating by $D$ multiplies the $7 \times 7$ block by $\tfrac12 \cdot 4 \cdot \tfrac12 = 1$ and the $42 \times 42$ block by $2 \cdot \tfrac14 \cdot 2 = 1$. Therefore

$$
W M' W^\top = I_7 \oplus M_{sS}
$$

holds in $\mathrm{Mat}_{49}(\mathbb{Q})$, and both sides lie in $\mathrm{Mat}_{49}(\mathbb{Z}_7)$. There is no remainder at any power of $7$. The integral matrix $U$ of Note 79 cannot see this, because it is not allowed to divide by $4$.

`MsS_mul_g_zero` (`[propext, Quot.sound]`) is $M_{sS} g_i = 0$. `G_diag` gives $G(o,o) = 2$ and `S_diag_zero` gives $S(o,o) = 0$, so the diagonal entry of $M_{sS}$ is $12 - 2 = 10$.

From $M_{sS} = S(S-3I)$ and the spectrum recorded in `depth02_cuts/REPORT.md` §3.1 (eigenvalues $-4$, $3$, $0$), one has the integral identity $M_{sS}(M_{sS} - 28 I) = 0$, and $\operatorname{rank}_{\mathbb{R}}(M_{sS}) = 15$. Over $\mathbb{Z}_7$, $28 = 4 \cdot 7$ with $4$ a unit, so every nonzero Jordan scale of $M_{sS}$ divides $7^1$.

### 2.2. Jordan splitting when the $\mathbb{F}_7$-rank is $13$

Note 79 §4, Steps C–G, is the input used here. It is not re-proved.

- `Order2Frame.Mp_sys_sq`, `frame_gram_sys`, `dual_eq_eig_sys`: $M'^2 = 7 M'$, the image lattice $N$ is positive definite of rank $22$, and $\det(N, B) = +7^{k_N}$ with $k_N = 15 - \operatorname{rank}_{\mathbb{F}_7}(M_{sS})$. File header: **PROVED (classical)**.
- `char_norm_sys_mod8_cf`: $B(w, w) \equiv 2 \pmod 8$. **PROVED (choice-free)**, `[propext, Quot.sound]`.
- van der Blij: the oddity of an odd unimodular $\mathbb{Z}_2$-lattice equals $B(w, w)$ modulo $8$. Cited.
- Conway–Sloane, SPLAG Chapter 15 §7: signature plus $p$-excesses equals the oddity modulo $8$. Signature $+22$, excess $0$ at $p \ne 7$, and the $7$-excess of $1^{\varepsilon_0(22-k_N)} \oplus 7^{\varepsilon_1 k_N}$ is the linear form checked by `oddity_N_rank_le_13` (no axioms) and `oddity_r_le_13` (`[propext, Quot.sound]`). The solutions are the even $k_N \in \{2, 4, \ldots, 14\}$, and $\varepsilon_1 = +1$ if and only if $k_N \equiv 2 \pmod 4$.

Hence

$$
r := \operatorname{rank}_{\mathbb{F}_7}(M_{sS}) = 15 - k_N \in \{1, 3, 5, 7, 9, 11, 13\}.
$$

That is Rule `R13`. A principal submatrix has $\mathbb{F}_7$-rank at most $r$, so at most $13$. The square-class step $\varepsilon_0 = \varepsilon_1$ is Note 79 Step F: after cancelling $7^{k_N}$ from $\det(N) = +7^{k_N}$, the two unit Gram determinants are squares of each other in $\mathbb{Z}_7^\times$. It is not a Lean theorem.

Now let $B = M_{sS}|_I$ be a principal submatrix with $\operatorname{rank}_{\mathbb{F}_7}(B) \in \{12, 13\}$. A principal rank is at most the rank of $M_{sS}$. The only allowed value that is at least $12$ is $13$. So the whole matrix has $r = 13$, $k_N = 2$, $\det(N) = +7^2$, and Step G forces $\varepsilon_1 = +1$. Step F then forces $\varepsilon_0 = +1$.

Combined with $W M' W^\top = I_7 \oplus M_{sS}$ and the scale restriction from $M_{sS}(M_{sS}-28I) = 0$, the odd-$p$ Jordan decomposition (Conway–Sloane, same chapter; $p = 7 \ne 2$) gives

$$
M_{sS} \cong_{\mathbb{Z}_7} J_1^{(13)} \oplus 7\, J_7^{(2)} \oplus 0_{27},
$$

with $J_1^{(13)}$ and $J_7^{(2)}$ unimodular over $\mathbb{Z}_7$. The unit part of $\det(N)$ is $+1$, so

$$
\det_{\mathbb{F}_7}(J_1^{(13)}) \cdot \det_{\mathbb{F}_7}(J_7^{(2)})
$$

is a square in $\mathbb{F}_7^\times$. The Legendre symbols therefore agree. $\varepsilon_0 = +1$ means $\det_{\mathbb{F}_7}(J_1^{(13)}) \in \{1, 2, 4\}$, and the same holds for $J_7^{(2)}$.

The nonzero squares modulo $7$ are $1^2 = 1$, $2^2 = 4$, $3^2 = 2$, and then they repeat. So the quadratic residues are $\{1, 2, 4\}$ and the nonresidues are $\{3, 5, 6\}$. In particular $-1 \equiv 6$ is a nonresidue, since $(-1)^{(7-1)/2} = -1$.

A symmetric $2 \times 2$ Gram matrix $A$ over $\mathbb{F}_7$ defines $Q(v) = v^\top A v$. Its discriminant is $-4 \det A$. Here $4$ is a square, so the discriminant is a square if and only if $-\det A$ is a square. If $\det A \in \{1, 2, 4\}$, then $-\det A$ is a nonresidue. A binary form over a finite field of odd characteristic represents $0$ nontrivially if and only if its discriminant is a square. Therefore $J_7^{(2)}$ is anisotropic: $v \ne 0$ implies $v^\top J_7^{(2)} v \not\equiv 0 \pmod 7$.

### 2.3. `Leg49` and `Rank2_49` at rank $13$ and at rank $12$

Let $P \subset I$ be an $\mathbb{F}_7$-pivot set of size $r \in \{12, 13\}$, with $B_{PP}$ invertible over $\mathbb{F}_7$, and let $F = I \setminus P$. One Hensel step from $X_0 \equiv B_{PP}^{-1} \pmod 7$ produces

$$
X_1 \equiv X_0(2I_r - B_{PP} X_0) \pmod{49},
$$

and the exact Schur complement satisfies $B_{PP} X_1 \equiv I \pmod{49}$. Set

$$
S_{49} = (B_{FF} - B_{FP} X_1 B_{PF}) \bmod 49, \qquad S_F = (S_{49}/7) \bmod 7.
$$

**Case $r = 13$.** The pivot block already spans the scale-$1$ summand $J_1^{(13)}$. The Schur complement on $F$ represents the restriction of $7 J_7^{(2)} \oplus 0_{27}$ to the vectors $w_f = e_f - B_{PP}^{-1} B_{P f}$. Dividing by $7$ and reducing modulo $7$, $S_F$ is the Gram matrix of $|F|$ vectors in the anisotropic plane $(\mathbb{F}_7^2, J_7^{(2)})$.

1. **`Rank2_49`.** Those vectors span a space of dimension at most $2$, so $\operatorname{rank}_{\mathbb{F}_7}(S_F) \le 2$. Every $3 \times 3$ minor of $S_F$ is $0$ in $\mathbb{F}_7$.
2. **`Leg49`.** A $2 \times 2$ principal minor is the determinant of the Gram matrix of two vectors $v, w$. If they are dependent the minor is $0$. If they are independent and $M$ is the matrix of their coordinates, the minor equals $(\det M)^2 \det(J_7^{(2)})$. The square $(\det M)^2$ lies in $\{1, 2, 4\}$, and so does $\det(J_7^{(2)})$. The product of two elements of $\{1, 2, 4\}$ is again in $\{1, 2, 4\}$:
   $1\cdot1 = 1$, $1\cdot2 = 2$, $1\cdot4 = 4$, $2\cdot2 = 4$, $2\cdot4 = 8 \equiv 1$, $4\cdot4 = 16 \equiv 2 \pmod 7$.
   A $2 \times 2$ principal minor of $S_F$ therefore lies in $\{0, 1, 2, 4\}$ and not in $\{3, 5, 6\}$.

**Case $r = 12$.** Rank $12$ on $I$ still forces the global rank to be $13$, by the list in §2.2. Let $p_{13} \notin I$ complete $P$ to a $13$-pivot set, with unit Schur complement $u_{13} \in \mathbb{Z}_7^\times$ against $P$, and write $b_f$ for the Schur entry of $p_{13}$ against $f \in F$.

Over $\mathbb{F}_7$ the Schur complement of an invertible $12 \times 12$ pivot inside a rank-$12$ matrix is the zero matrix. Bordering by $p_{13}$ and eliminating $P$ leaves the Schur block

$$
\begin{pmatrix} 0 & b \\ b^\top & u \end{pmatrix}
$$

on $F \cup \{p_{13}\}$. If some $b_f \not\equiv 0 \pmod 7$, the principal $2 \times 2$ minor on $\{f, p_{13}\}$ equals $-b_f^2 \not\equiv 0$. That block has rank $2$, and the bordered principal submatrix has $\mathbb{F}_7$-rank $12 + 2 = 14$. Rule `R13` forbids rank $14$. Therefore $b \equiv 0 \pmod 7$, so $b = 7 \tilde b$ with $\tilde b \in \mathbb{Z}_7^{|F|}$.

Eliminating $p_{13}$ changes the Schur complement on $F$ by

$$
- b\, u_{13}^{-1}\, b^\top = -49\, \tilde b\, u_{13}^{-1}\, \tilde b^\top \equiv 0 \pmod{49}.
$$

So $S_{49}$, and with it $S_F \bmod 7$, is the same matrix one obtains from a genuine rank-$13$ pivot set. `Leg49` and `Rank2_49` at $r = 12$ are the rank-$13$ statements. The factor $49$ is why the congruence is modulo $49$ and not merely modulo $7$.

`Z2Mod7Frame.symm_border_rank_jump_inv` (`[propext, Quot.sound]`) is the divisibility form of a unit border: a quasi-inverse modulo $p$ of the pivot, together with a unit $2$-dimensional Schur factor, remains a quasi-inverse of the bordered matrix. The minor $-b_f^2$ above is the argument this cut uses.

The free row coming from $g_0$ is `MsS_mul_g_zero`: $M_{sS} g_0 = 0$. By the definition of $g$, the vector $g_0$ is supported on the $12$ orbits incident to edge $0$. In the line-$0$ chart of the $R_0$ catalog those orbits are numbered $0..11$. That kernel vector occupies one row of $S_F$. It does not change the two bullet points above.

### 2.4. `Val7_Odd`, and why it is false at rank $12$

Keep $r = 13$, so there is no missing scale-$1$ pivot. A second Hensel step gives $X_2$ with $B_{PP} X_2 \equiv I_{13} \pmod{343}$. For a free index $x$ the scalar Schur complement is

$$
s_x = 10 - c_P^\top B_{PP}^{-1} c_P \in \mathbb{Z}_7.
$$

Section 2.2 puts this scalar on the scaled anisotropic plane:

$$
s_x = 7\, v^\top J_7^{(2)} v, \qquad v \in \mathbb{Z}_7^2.
$$

Write $v = 7^k u$ with $u \notin 7\mathbb{Z}_7^2$, or $v = 0$. If $v = 0$ then $s_x = 0$ and the $7$-adic valuation is $\infty$. If $v \ne 0$ then $u \bmod 7$ is a nonzero vector, so anisotropy gives $7 \nmid u^\top J_7^{(2)} u$. Hence

$$
s_x = 7^{2k+1} \cdot (\text{a unit of } \mathbb{Z}_7),
$$

and $v_7(s_x)$ is odd. In particular $v_7(s_x) \ne 2$. The same applies to any $\mathbb{F}_7$-null combination of two free rows: the combination is one vector of the anisotropic plane, so its value has odd valuation or is zero.

The implemented test, at $r = 13$ only, rejects a diagonal or a degenerate $2 \times 2$ null value when the representative modulo $343$ is $0 \pmod{49}$ and not $0 \pmod{343}$. That residue has valuation exactly $2$.

**At $r = 12$ the same test is not a consequence of anisotropy.** The missing pivot shifts $s_x$ by $-49\, \tilde b_x^{\,2} u_{13}^{-1}$. This term is $0 \pmod{49}$, so it is invisible to `Leg49`. It need not be $0 \pmod{343}$: if $\tilde b_x$ and $u_{13}$ are units, the valuation of the shift is exactly $2$. A vector that is anisotropic at scale $7^1$ can be moved to valuation $2$ by that shift. `Val7_Odd` is therefore enabled only at $r = 13$.

The control `CASE val7_rk12_v7_2_must_pass RAWMOD343 1` in `controls_suite_v2.txt` (line 4247) is the boundary instance: a rank-$12$ matrix whose mod-$343$ data would fail the valuation test must still be accepted. Both `controls_v2_e1.log` and `controls_v2_e2.log` record `PASS`. That is a check of the two implementations. It is **EXPLORED**.

### 2.5. The inline $\mathbb{F}_7$ equations

Let $v$ be a row of a basis of $\ker_{\mathbb{F}_7}(M_{sS}|_I)$, so $v^\top B \equiv 0 \pmod 7$. At global rank $13$, an extension column $c$ of a new orbit $x$ satisfies $v^\top c \equiv 0 \pmod 7$. Otherwise the rank would rise by $2$, to at least $14$, which `R13` forbids. The column used by the engines is

$$
c_j = -G[x, w_j] - 4 s_j.
$$

Then

$$
v \cdot (-G[x,\cdot]) + (-4)\,(v \cdot s) \equiv 0 \pmod 7,
$$

so $(-4)(v \cdot s) \equiv -\, v\cdot(-G[x,\cdot])$. Now $-4 \equiv 3 \pmod 7$ and $3 \cdot 5 = 15 \equiv 1$, so $(-4)^{-1} \equiv 5$. Multiplying by that inverse and by the remaining minus sign produces the coefficient $-5 \equiv 2 \pmod 7$:

$$
v \cdot s \equiv 2\, \bigl(v \cdot (-G[x,\cdot])\bigr) \pmod 7.
$$

Right-to-left elimination over $\mathbb{F}_7$, with the pivot coefficient normalised to $1$, is Gaussian elimination on these linear equations. A zero row with nonzero right-hand side is the empty set. The equations are equivalent to $v^\top c \equiv 0$; they do not add a constraint beyond `R13`.

---

## 3. Structural cuts and the line-0 symmetry

### 3.1. Pre-CD08 laws, one theorem each

The search names and the Lean theorems are not the same list. The correspondence that the sources support is the following.

| Search name | Lean theorem | Axiom set on the last logged print |
|---|---|---|
| quotient bridge | `Matrix99.Z2Quotient.quotient_forward` | `[propext, Quot.sound]` |
| hZ2 from an empty quotient | `Matrix99.Z2Quotient.noInvolution_of_noQuotient` | `[propext, Quot.sound]` |
| CD08, $M_{sS}^2 = 28 M_{sS}$, rank $\le 15$ | `Z2CD08.idem_sS`, `Z2CD08.no_sys_of_rank_sS`, and the three siblings `idem_rS` ($21$), `idem_sQ` ($14$), `idem_rQ` ($105$) | `[propext, Quot.sound]` |
| `bu3` | `Z2BlockUnion3.no_block_union3_sys` | `[propext, Quot.sound]` (last print; an earlier print in the same log carries `sorryAx`) |
| partner $K_{1,3}$ | `Z2BlockUnion3.no_K13_partner_cycle_sys` | `[propext, Quot.sound]` |
| `SingleArc` | `Z2SingleArc.single_arc` | `[propext, Quot.sound]` |
| `arc_partner` | `Z2SingleArc.arc_partner`: $Q(o, o^1) = 1$ and $Q(o, p) = 2$ imply $M_q(o, p) = 0$ | `[propext, Quot.sound]` |
| `a1_star_cross` | `Z2BaseAB.a1_star_cross`: $Q(o, p) = 2$ and $M_q(o, p) = 1$ imply $Q(p, o^1) = 0$ | `[propext, Quot.sound]` |
| `BaseAB` two-star form | `Z2BaseAB.a1_two_star` | `[propext, Quot.sound]` |
| `A3` | `Z2ApexCycle.apex_partner_avoids` (no axioms) and `conway_apex_partner_avoids` on `ConwayAdj` | `[propext, Quot.sound]` for the `ConwayAdj` form |
| single-arc summary on a quotient | `Z2BlockUnion3.single_arc_summary` | `[propext, Quot.sound]` |

`Z2CD08.L3` and `Z2CD08.L4` are the idempotent identities `tr`-style lemmas at lines 212 and 145 of `Conway/Z2CD08.lean`. They are not among the `#print axioms` lines of that file, and they are not the search predicates `L3–L5`.

The search predicates, named in Note 73 §1 as partial `(So)`, edge supply, and pair supply, are the function `l345_extend` in `engine1_d1.cpp` (the same three inequalities are specified for Engine 2). On a `QuotientSystem` they read as follows.

- **`L3`.** `sys_So` says $\sum_w g(e, w)\, S(x, w) = 0$ (`[propext]`). Entries of $S$ lie in $\{-1, 0, 1\}$, and $S(x, w) \ne 0$ if and only if $Q(x, w) = 1$. The placed signed sum on edge $e$ therefore has to be cancelled by the unplaced orbits on $e$, and the absolute value of that cancellation is at most the unplaced $Q$-mass `need` $= (4 - 2 E(e, x)) - (\text{placed } Q\text{-mass})$. If the placed signed sum already exceeds `need`, the row is impossible.
- **`L4`.** The same unplaced mass `need` cannot exceed what the unplaced orbits can supply. Each contributes at most $1$, and one extra $1$ is available when the unique entry $2$ has not been used and at least one orbit remains. `need` larger than that supply is impossible. The inequality is an upper bound, so it does not require the entry $2$ to lie on this edge.
- **`L5`.** The off-diagonal conjunct of `QuotientSystem` says that for $x \ne y$,
  $\sum_w Q(x, w) Q(y, w) + Q(x, y) + M_q(x, y) = 4$.
  The defect after the placed orbits is the $Q$-mass still required on common neighbours. If that defect exceeds the remaining row-sum budget of both rows, the pair is impossible.

These three inequalities are consequences of the definition. They are not separate named theorems, and the C++ that evaluates them is **EXPLORED**.

### 3.2. The hierarchy `hier`

Line types, read on the $12$ orbits of one matching edge:

- **star:** some $Q = 2$ between two different bases of the line;
- **single_arc:** no such $Q = 2$, and some mate entry $Q(2c, 2c+1) = 1$;
- **kneser0:** neither.

A kneser0 line is **kneser0_C4** when four distinct orbits on it carry a $4$-cycle of entries $Q = 1$, and **kneser0_noC4** otherwise.

The order used as a canonical choice of line $0$ is

$$
\mathrm{star} < \mathrm{single\_arc} < \mathrm{kneser0\_C4} < \mathrm{kneser0\_noC4}.
$$

Every quotient has at least one line of globally least type. Fix that line as line $0$. Extensions $x \ge 12$ are then constrained exactly by that choice (`PHASE7_SPEC.md` §3.1, and `compute_hier` in both `engine1_d1.cpp` and `engine2_d1.cpp`):

- least type star (`hier_tier = 0`): no extra forbid, and `no_c4` is false;
- least type single_arc (`hier_tier = 1`): no later star, that is no $Q(x, w) = 2$ with $M_q(x, w) = 1$; `no_c4` is false;
- least type kneser0 (`hier_tier = 2`): no later star and no later mate entry $Q(x, x \oplus 1) = 1$;
- `no_c4` is true only when `hier_tier = 2` and line $0$ itself has no $Q = 1$ $4$-cycle.

The last clause is the whole of the soundness for $C_4$. If any line carried a $Q = 1$ $4$-cycle, a least line would be a kneser0_C4 line or something smaller, and the representative with that line as line $0$ would have `no_c4` false. Forbidding a $C_4$ on a later line, while line $0$ is a kneser0 line with no $C_4$, only deletes graphs that have another representative in the kneser0_C4 class.

**The Track B3 bug.** `step3_final_benchmark_and_audit.py` lines 585–587 set `no_c4_hier = (c4 == 0)` on a `single_arc` block as well as on a kneser0 block. A graph with one single_arc line that has no $C_4$, one kneser0 line that has a $C_4$, and no star line is then rejected with either line as line $0$: the single_arc choice forbids the $C_4$, and the kneser0 choice forbids the mate entry. The Knuth figures in `depth02_cuts/REPORT.md` that include this `hier` were produced by that rule. They are measurements of an unsound cut. **EXPLORED**, and not a size for the repaired `D1` engines.

Both engines set `no_c4 = false` on `hier_tier = 1`. Engine 1 comments the assignment "NEVER set no_c4 on single_arc"; Engine 2 comments "MUST be false on single_arc". The repaired rule is the one specified in `PHASE7_SPEC.md` §3.1.

### 3.3. `sym_max_d0` and `sym_d1`

The line-$0$ chart has $6$ bases and a sign on each of $7$ coordinates (the $6$ bases and one global gauge). The specification in `PHASE7_SPEC.md` §3.3 enumerates $6! \cdot 2^7 = 720 \cdot 128 = 92{,}160$ signed maps. This note recomputed that product.

The catalog regenerator enumerates $Q$ with the smaller group $S_6 \ltimes (\mathbb{Z}/2)^6$, order $720 \cdot 64 = 46{,}080$, implemented by `init_symmetry_group` (mate swap inside each base, no extra gauge bit). `canonicalize_QS_full92160` runs the $92{,}160$ loop and assigns one common gauge $\eta \in \{\pm 1\}$ to every orbit of a given element. The transformed sign entry is $\eta_i \eta_j S$, and $\eta_i = \eta_j$, so the gauge cancels. The log line

```text
Verified 20 blocks: identical canonical keys, exact stab92 == 2 * stab46080.
```

is a sample of $20$ blocks, not a check of all $2{,}848$. It is what a kernel of order $2$ produces. It is **EXPLORED** evidence for those $20$ blocks.

`reduce_by` keeps the lexicographically first child in each orbit of the stabilizer of the data already placed. At depth $0$ the group is the setwise stabilizer of the root block, restricted to maps that fix the chosen orbit $x_0$, and $x_0$ is chosen among at most six maximum-stabilizer candidates in the static triangle order (`sym_max_d0`). At depth $1$ the group is the stabilizer of the placed depth-$0$ child, restricted to maps that fix $x_1 = x_0 \oplus 1$ (`sym_d1`). From depth $2$ on, the specification applies no further orbit cut; the remaining order is `dyn_tri_after(x_0)`.

Existence is preserved because every kept child is a real child, every discarded child is the image of a kept child under a symmetry that fixes the ancestor, and deeper nodes are not identified across different ancestors. The argument is the orbit lemma for a group acting on the set of partial labelings. It is not formalized in Lean. The C++ that builds the $92{,}160$ tables is **EXPLORED**.

---

## 4. Clean-room catalog of the $2{,}848$ blocks

Source: `scratch/r00_engine_20261129/phase7_d1_engine/code/regen_r00_cleanroom.cpp` ($1{,}211$ lines) and `logs/regen_r00_cleanroom.log` ($42$ lines).

The translation unit includes only the C++ standard library (`<algorithm>` through `<vector>`, lines 11–25). It includes no project header and no file from `cpp_exact_engine/`. The comment at the top names `QuotientSystem`, the four CD08 matrices, and `no_block_union3_sys` as the definitions it transcribes. This note did not diff the file against the generator that first wrote `data/r00_all_2848.txt`.

What the program actually checks, read off the source:

- line $0$ only, $12$ orbits, $K = \emptyset$ enforced by $Q(a, a \oplus 1) \le 1$;
- diagonal $Q = S = 0$, symmetry, $Q \in \{0, 1, 2\}$, $S \in \{-1, 0, 1\}$, $S \ne 0$ exactly on $Q = 1$, row sum of $Q$ equal to $2$, row sum of $S$ equal to $0$, at most one entry $2$;
- the pairwise defect $d_Q \ge |r_S|$ with even $d_Q - r_S$, the partial form of the `(U)` and `(S)` equations on the placed $12 \times 12$ block;
- CD08 by exact symmetric fraction-free Bareiss: $M_{sQ}$ and $M_{rQ}$ on $Q$, then $M_{sS}$ and $M_{rS}$ on $S$, with the rank caps $15, 20, 15, 20$;
- `passes_bu3`: no $3$-subset of the six bases is closed under $Q > 0$.

A text search of this file for `float`, `double`, `cmath`, and `fenv` hits only the comment that claims there are none. The log's own arithmetic line is the one to cite:

```text
Bareiss max |minor| observed     : 552911216400000000
Bareiss 256-bit fallbacks used   : 0
Floating-point operations        : 0
```

The $256$-bit path exists in the source and was not taken on this run. Elapsed time recorded in the log: $4.727\,\mathrm{s}$.

### 4.1. The labelled count $42{,}903{,}835$

`analytical_labelled_Q_count` is inclusion-exclusion for $2$-regular graphs on $12$ labelled vertices whose components are a $Q = 2$ edge or an even $Q = 1$ cycle of length at least $4$, with none of the six mate pairs $\{2b, 2b+1\}$ used as a $Q = 2$ edge.

Let $c_m$ be the number of such graphs on $2m$ labelled vertices with the mate restriction not yet imposed. The recurrence in the source, recomputed for this note, is $c_0 = 1$ and, for $n = 2m$,

$$
c_m = (n-1)\, c_{m-1} + \sum_{\substack{L = 4 \\ L \,\mathrm{even}}}^{n} \frac{(n-1)!}{2\,(n-L)!}\, c_{m - L/2}.
$$

The values are

$$
c = (1,\ 1,\ 6,\ 120,\ 5{,}250,\ 395{,}010,\ 45{,}197{,}460).
$$

Inclusion-exclusion over $j$ prescribed mate pairs forced to be $Q = 2$ edges, with $\binom{6}{j} \in \{1, 6, 15, 20, 15, 6, 1\}$, gives the terms

$$
\begin{align*}
&+45{,}197{,}460 - 2{,}370{,}060 + 78{,}750 - 2{,}400 + 90 - 6 + 1 \\
&= 42{,}903{,}835.
\end{align*}
$$

The log reports the same integer as the orbit-stabilizer sum of the canonical $Q$ classes ($1{,}464$ classes, $22{,}691$ leaves). The equality is an assertion inside this one program: the enumerator and the closed form share the process. This note recomputed the closed form only. A second enumeration was not run.

### 4.2. The $2{,}848$ classes

The log, and the arithmetic $1{,}116 - 1{,}089 = 27$, $1{,}203 - 1{,}178 = 25$, $584 - 581 = 3$, $27 + 25 + 3 = 55$, $2{,}903 - 55 = 2{,}848$, $97{,}742{,}440 - 309{,}760 = 97{,}432{,}680$:

| Stage | Classes | Labelled by $\|G_{\mathrm{eff}}\| = 46{,}080$ | Strata (star, single_arc, kneser0) |
|---|---:|---:|---|
| $Q$ classes, before pairwise and CD08 | $1{,}464$ | $42{,}903{,}835$ | — |
| $Q$ passing CD08 on $(sQ, rQ)$ | $1{,}464$ | — | — |
| $(Q, S)$ tried | $3{,}954$ | — | — |
| failed line-$0$ / pairwise | $594$ | — | — |
| failed CD08 on $(sS, rS)$ | $0$ | — | — |
| valid before `bu3` | $2{,}903$ | $97{,}742{,}440$ | $(1{,}116,\ 1{,}203,\ 584)$ |
| killed by `bu3` | $55$ | $309{,}760$ | — |
| surviving $R_0$ catalog | $2{,}848$ | $97{,}432{,}680$ | $(1{,}089,\ 1{,}178,\ 581)$ |

`data/r00_all_2848_meta.tsv` has $2{,}849$ lines (one header). Column `stratum` counts $1{,}089$ star, $1{,}178$ single_arc, $581$ kneser0. The log's comparison with `data/r00_all_2848.txt` records $0$ constraint failures, $0$ duplicate canonical classes, $0$ stratum-header mismatches, intersection $2{,}848/2{,}848$, and the verdict `PASS`. That match is one program reading one file. **EXPLORED**.

SHA-256 (`shasum -a 256` on 2026-12-02):

| File | SHA-256 |
|---|---|
| `code/regen_r00_cleanroom.cpp` | `7c8aad5e66719915ba62022673c80e92630318a546ac14f5d518fe7f980e584b` |
| `data/r00_all_2848_meta.tsv` | `8892a46faf4344d4c1145bd974dbabdb3ab218d8d281231eca1331774c79c277` |
| `logs/regen_r00_cleanroom.log` | `2223a6f26c5772ecd7b5ff9bd33d7e190bcc32e04c76dfb95ce11a676fc919e6` |

---

## 5. What is still required before `r00` is **COMPUTATIONALLY VERIFIED**

`AGENTS.md` §2 requires all five criteria. Missing any one of them leaves the result **EXPLORED**.

1. **Exact arithmetic.** Engine 2's specification is integer GMP with `rem = 0` on every Bareiss division. Engine 1's specification is outward-rounded IEEE-754 with `FE_UPWARD` / `FE_DOWNWARD` self-tests and `-ffp-contract=off -fno-fast-math`. The catalog regenerator logged $0$ floating-point operations and $0$ uses of the $256$-bit fallback. A full $2{,}848$-block run with those flags, and with the logs kept, is not in this workspace. **Open.**
2. **Two independent implementations.** Engine 1 and Engine 2 are separate translation units. `REPORT.md` records bit-for-bit agreement on the Phase 7 suites ($K3$ $4{,}411/4{,}411$, $P4$ $200/200$, three depth-$2$ subtrees, a $50$-block cap). Those suites are not the $2{,}848$ blocks. Both engines must exhaust the same $2{,}848$ blocks and match on every root line. **Open.**
3. **Audited reduction and independent instances.** All mathematical pruning rules in §1–§3 are now **PROVED** in Lean 4 on `QuotientSystem Q S`: combinatorial cuts `L3–L5`, `hier`, and depth-0/depth-1 orbit lemmas (`Conway/Z2D1Reduction.lean`, `Conway/Z2R00CombCuts.lean`, **PROVED (choice-free)**), and the complete 7-adic chain `M1–M9` (`Milgram`, `van der Blij`, `R13`, `R13+Leg`, `Leg49`, `Rank2_49`, unconditional `Val7_Odd`, and $r = 12$ $O(49)$ invariance in `ConwayLattice/ConwayLattice/R13*.lean`, **PROVED (classical)**; see Note 81). No external oddity or Jordan-splitting paper citation remains. The remaining Criterion 3 items outside Lean are the C++ code correspondence (`hcov`, `hch`, Hensel inversion) and a second independent enumeration of the $42{,}903{,}835$ labelled graphs (the catalog match in §4 is from one clean-room generator).
4. **Controls.** The $80/80$ suite, including `val7_rk12_v7_2_must_pass`, passed on both engines. The $363/363$ Gate 0 figure in `depth02_cuts/REPORT.md` is a Python run of the earlier cut set. Positive controls for every rule that is active on the full `r00` run still have to be the controls of that run. **Open for the full run.** The existing $80/80$ logs are **EXPLORED**.
5. **Reproducibility on disk.** Source, flags, inputs, full logs, and a SHA-256 manifest under `proofs/`, for both engines, on all $2{,}848$ blocks. Not present. The three hashes in §4 cover the regenerator, the meta table, and its log only.

Until those close, `r00` and `hZ2` remain **PENDING**. A future pair of matching `s UNSATISFIABLE`-style exhaustions would still be **COMPUTATIONALLY VERIFIED** only, and only after the five rows above are actually met. It would not be a Lean proof.
