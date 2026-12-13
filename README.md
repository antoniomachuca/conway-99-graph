# Conway's 99-Graph Problem: Formalization and Symmetry-Restricted Search

**Author:** Antonio Machuca — Universidad Rey Juan Carlos, Madrid, Spain  
**Contact:** [am.machuca.2023@alumnos.urjc.es](mailto:am.machuca.2023@alumnos.urjc.es) / [contactoantoniomachuca@gmail.com](mailto:contactoantoniomachuca@gmail.com)  
**Branch:** `feat/aut-trivial-reduction`  
**Documentation Date:** 13 December 2026  

---

## 1. Project Overview and Status

This repository contains a formalization in Lean 4 and verified computational searches for a strongly regular graph with parameters $(99, 14, 1, 2)$ (Conway's 99-graph problem).

The existence problem of the graph remains **open**.

The primary formal reduction is `Matrix99.conway_aut_trivial_of_hypotheses` in `Conway/GrandClassification.lean`. The theorem states:

> Every automorphism of a graph matrix $A$ that satisfies `ConwayAdj A` is the identity ($\mathrm{Aut}(G) = \{1\}$).

This theorem is **COMPILED** as a conditional deduction in Lean 4. It depends on five hypotheses (hLit was removed on 16 October 2026; it is now the theorem `conway_literature_bounds`):

$$\mathrm{hZ2} \land \mathrm{hP11} \land \mathrm{hF3} \land \mathrm{hT6} \land \mathrm{hT27} \implies \mathrm{Aut}(G) = \{1\}$$

Since 21 October 2026, every automorphism of order 3 is excluded by theorems (`Matrix99.conway_no_z3_fpf` and `Matrix99.conway_no_z3_fixed3`, Section 3). The variant `Matrix99.conway_aut_trivial_of_hZ2_hP11` (`ConwayLattice/GrandClassificationDisc.lean`) depends on two hypotheses only:

$$\mathrm{hZ2} \land \mathrm{hP11} \implies \mathrm{Aut}(G) = \{1\}$$

Since 24 November 2026, order 11 is excluded in the Lean kernel (Section 1.1), so hP11 is no longer a hypothesis. The variant `Matrix99.conway_aut_trivial_of_hZ2` (`ConwayLattice/GrandClassificationOrder11.lean`) depends on one hypothesis:

$$\mathrm{hZ2} \implies \mathrm{Aut}(G) = \{1\}$$

It is **PROVED** (classical) as an implication, axioms `[propext, Classical.choice, Quot.sound]`. Since 10 December 2026, hZ2 is **COMPUTATIONALLY VERIFIED**, not PROVED: `NoKEdge` (K ≠ ∅) and `r00` (K = ∅) are both COMPUTATIONALLY VERIFIED (Section 2.9). So $\mathrm{Aut}(G) = \{1\}$ is **COMPUTATIONALLY VERIFIED**, not PROVED. This is neither a proof that the graph does not exist nor a formal proof that it is rigid.

All proofs contain **0 `sorry`** and **0 `sorryAx`**. Almost all modules in `Conway/` use only the axioms `[propext, Quot.sound]` (choice-free); `Conway/Z2TTSGrid.lean` (`conway_grid_perfect`) and the Mathlib modules in `ConwayLattice/` use `[propext, Classical.choice, Quot.sound]` (classical).

### Operational Status of the Hypotheses

| Hypothesis | Mathematical Description | Status | Validation Scope |
|---|---|---|---|
| **hLit** | Literature restrictions on prime orders $p \notin \{2, 3\}$ and fixed points | **PROVED** (choice-free) | Fully formalized in Lean 4 kernel (`conway_literature_bounds`). Axioms: `[propext, Quot.sound]`. |
| **hP11** | No fixed-point-free automorphism of order 11 | **Not needed** (superseded) | Covered by `Matrix99.no_rowZeroSorted` and `conway_literature_bounds_kernel`, **PROVED** (choice-free), axioms `[propext, Quot.sound]` (Section 1.1). The Lean-exported $9 \times 9$ orbit matrix CNF (`cnfZ11`) stays refuted at CNF scope (CaDiCaL and Kissat `s UNSATISFIABLE`, DRAT `s VERIFIED` by `drat-trim`) as independent evidence. |
| **hT27** | No fixed-point-free automorphism of order 3 with trace $T = 27$ | **PROVED** (CNF scope) | Six Lean-exported CNFs (`cnfB 6/7/8/9/11`, `cnfS10`): `s UNSATISFIABLE` by CaDiCaL 1.9.5, DRAT proofs `s VERIFIED` by `drat-trim` (`proofs/z3_fpf_t27/audit_manifest.json`). Also covered by `conway_no_z3_fpf`, **PROVED** (classical). |
| **hZ2** | No involution with one fixed point | **COMPUTATIONALLY VERIFIED** (10 December 2026, Section 2.9); not PROVED | No twin matching edge: **PROVED** (choice-free) on 23 October 2026 (`noTwinEdge`, Theorem P, Section 2). Theorem P′ (`noKDeg3`): no matching edge has three distinct kind-2 edge-pairs, **PROVED** (choice-free). `noInvolution_iff_kdeg2` reduces hZ2 to residuals whose kind-2 graph has maximum degree at most 2. hZ2 is equivalent to case q0, no residual with all seven edges non-twin (`noInvolution_iff_q0`). Case q0 is open. The reduction to 12 CNF instances (`noInvolution_of_cnf12`) still holds. K-type route: r08–r28, r07 and r06 refuted (CNF scope, Sections 2.4–2.5). K ≠ ∅ (all of r01–r28 at once, claim `NoKEdge`): **COMPUTATIONALLY VERIFIED** on 22 November 2026, not PROVED (Section 2.6); in Lean r01–r05 stay open. r00 (K = ∅): **COMPUTATIONALLY VERIFIED** on 10 December 2026, not PROVED (Section 2.9). |
| **hF3** | No automorphism of order 3 with three fixed points | **Not needed** (superseded) | Covered by `conway_no_z3_fixed3`, **PROVED** (classical). The SAT route (24 case CNFs, normal-form CNF) never reached a verdict. |
| **hT6** | No fixed-point-free automorphism of order 3 with trace $T = 6$ | **Not needed** (superseded) | Covered by `conway_no_z3_fpf` and `noZ3FpfT6_holds`, **PROVED** (classical). The SAT route (11 open $\sigma$ cases of `cnfT6S n b`) never reached a verdict. |

### 1.1 Order 11 in the Kernel (24 November 2026)
* **Theorem `Matrix99.no_rowZeroSorted`:** no `Z11OrbitMatrix` (the $9 \times 9$ orbit matrix of a fixed-point-free automorphism of order 11) has row 0 non-increasing on columns 1..8. With `conway_no_order11_fpf_of_no_sorted` this excludes order 11. **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
  * **Search:** `Z11Kernel.search` (`Conway/Z11Kernel.lean`) enumerates rows as base-6 codes with row sums 14, $B^2 + B = 12I + 22J$, diagonal in $\{0, 2, 4\}$, entries at most 5 and row 0 sorted.
  * **Bridge:** `Z11Kernel.search_hits` (`Conway/Z11KernelHit.lean`): every row-0-sorted matrix is returned by the search. Axioms: `[propext, Quot.sound]`.
  * **Emptiness:** `Z11Kernel.empty_0` (`Conway/Z11Kernel/E0.lean`), assembled from 8809 generated modules under `Conway/Z11Kernel/` (6309 `decide +kernel` leaves, 2500 rewrite steps, 26,492 theorems). Axioms: `[propext]`. Generator: `scripts/gen_z11_kernel.py`.
  * **Positive control:** `Z11Kernel.row0_enum` (`Conway/Z11KernelRow0.lean`): the same search stopped after row 0 returns the 7 sorted row-0 codes.
* **Theorem `Matrix99.conway_aut_trivial_of_hZ2`:** $\mathrm{Aut}(G) = \{1\}$ given hZ2. **PROVED** (classical) as an implication. Axioms: `[propext, Classical.choice, Quot.sound]`.

---

## 2. Results Added on 22–23 October 2026: hZ2

Subsections 2.1–2.8 are dated records: where they call hZ2 or r00 **PENDING**, that was the state on their date. The current status is in Section 1 and Section 2.9.

### 2.1 No Twin Matching Edge (`Conway/Z2NoTwinEdge.lean`)
* **Theorem `Matrix99.Z2NoTwinEdge.noTwinEdge` (Theorem P):** No flip-invariant Conway residual has a matching edge whose six edge-pairs are all of kind 2:
  $$\neg \exists X, i, \quad \mathrm{FlipConway}(X) \land \forall c \ni i,\ \mathrm{K2}(X, c)$$
  * **Status:** **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
  * **Mathematical basis:** a parity count at a twin edge. A sum $S$ over the 30 orbits that avoid the twin edge equals $63$, and every orbit term is even (`docs/hz2_paths/11_sparse_cubes.md` §1). The only input that needs $k = 14$ is the saturation step `Z2TwoTwin.sB_oneG`. Formalization notes: `docs/hz2_paths/12_theoremP_lean.md`.
* **S1 (`Z2Q0Deg3.sB_oneK`) and Theorem P′ (`Z2Q0Deg3.noKDeg3`):** One kind-2 edge-pair gives every orbit over a disjoint edge-pair exactly one neighbour orbit. The row sums are $2\cdot(12-2) = 20 = 2\cdot C(5,2)$, and that identity is the only input that needs $k = 14$. No matching edge carries three distinct kind-2 edge-pairs. **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`. `noInvolution_iff_kdeg2` states that hZ2 holds iff no residual has kind-2 graph of maximum degree at most 2. This is a reduction. hZ2 stays **PENDING**. Notes: `docs/hz2_paths/14_q0_kind2_saturation.md`.
* **Theorem `noInvolution_iff_q0`:** $hZ2 \iff$ no flip-invariant Conway residual has all seven matching edges non-twin (case q0). This is a reduction. hZ2 stays **PENDING**.
* **Theorem `Z2TwoTwin.noTwoTwin` (`Conway/Z2TwoTwin.lean`):** No residual has two quotient-twin edges. **PROVED** (choice-free). Theorem P gives it again (`noTwoTwin'`) and gives `noTwin` again (`noTwin'`).
* **Scope:** Theorem P refutes no CNF. The cube runs of `docs/hz2_paths/10_twin_count.md` use a Python-encoded even-quotient CNF, so their verdicts are **EXPLORED**. Case q0 is open.

### 2.2 Identities of the 42-Orbit Quotient
* `Conway/Z2QuotientEven.lean`, `Z2QuotientMate.lean`, `Z2QuotientMod7.lean`, `Z2QuotientSpectrum.lean`: eigenvectors of $M_q$, the partner types of a row, $(S - 3I)(S + 4I) = -G$ and its form modulo 7, $S g_i = 0$, $\mathrm{tr}\, S^2 = 420$.
  * **Status:** **PROVED** (choice-free). None of them refutes a `QuotientSystem`. The multiplicities of the hand spectra are not proved (`docs/hZ2_quotient.md`).

### 2.3 Cube Trees for the 12 Remaining Subcases (`Conway/Z2Cubes12.lean`, `Conway/Z2CubesLevel3.lean`)
* `noInvolution_of_cubes12` (456 cubes) and `noInvolution_of_cubes_level3` (15,576 cubes): hZ2 follows from the refutation of every cube. **PROVED** (choice-free) as implications.
* The cube refutations are not complete. `AGENTS.md` §7 and `docs/hZ2_plan.md` record which cubes have a `drat-trim` `s VERIFIED` certificate. The 15,132 positive level-3 leaves are **PENDING**.

### 2.4 K-Type r07 (20 November 2026, `Conway/Z2SymTree.lean`, `Conway/Z2R07Sym*.lean`)
* `Z2SymTree`: cube trees whose leaves are either external DRAT refutations or symmetry folds. A fold relabels the residual by a matching-preserving permutation that fixes the K-vector; the kernel checks it (`STree.check`, `kill`).
* `R07Sym.no_r07`: no flip-invariant Conway residual has K-type r07 (K = {0, 11, 18}), given the refutation of the 18,404 cubes `r07Cubes`. **PROVED** (choice-free) as an implication. Axioms: `[propext, Quot.sound]`. `noInvolution_of_ktype_mixed_r07` reduces hZ2 to r00 (K = ∅, 12 subcases) and r01–r06, using the v1 certificates of r08–r28 (`docs/hz2_paths/54_ktype_certificates.md`).
* The 18,404 cube refutations: **PROVED** at CNF scope (CaDiCaL/Kissat `s UNSATISFIABLE`, drat-trim `s VERIFIED`; `proofs/z2_r07_sym/`). The Lean cube export equals the solved set. hZ2 stays **PENDING**: r00–r06 have no certificate. Note: `docs/hz2_paths/75_r07_symmetry_tree.md`.

### 2.5 K-Type r06 (20 November 2026, `Conway/Z2SymCert.lean`, `Conway/Z2R06Cert*.lean`, `Conway/Z2R06R07Hook.lean`)
* `Z2SymCert`: levelled symmetry certificates. Each level lists cubes that are either refuted by DRAT or split, and every leaf of a split folds by a kernel-checked permutation (matching preserving, fixing the K-vector) onto a cube of the next level (`chain_kill`, `none_of_chain`). Its size grows linearly with the number of stages. **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
* `R06Cert.no_r06`: no flip-invariant Conway residual has K-type r06 (K = {0, 6, 15}), given the refutation of the 151 cubes `r06Cubes` (26 levels, 217 reps). **PROVED** (choice-free) as an implication. Axioms: `[propext, Quot.sound]`. `noInvolution_of_ktype_mixed_r06_r07` reduces hZ2 to r00 (K = ∅, 12 subcases) and r01–r05, using the v1 certificates of r08–r28. **PROVED** (choice-free) as an implication. Axioms: `[propext, Quot.sound]`.
* The 151 cube refutations: **PROVED** at CNF scope (CaDiCaL 2.1.3 `s UNSATISFIABLE`, drat-trim `s VERIFIED`; `proofs/z2_r06_sym/`). The Lean cube export equals the solved set; kernel negative controls reject mutated certificates. hZ2 stays **PENDING**: r00–r05 have no certificate. Note: `docs/hz2_paths/76_r06_levelled_certificate.md`.

### 2.6 K ≠ ∅ for All K-Types (22 November 2026, `Conway/Z2KNonEmpty*.lean`, note 77)
* **Claim `NoKEdge`:** no flip-invariant Conway residual has a kind-2 base, so the K-types r01–r28 admit no residual. **COMPUTATIONALLY VERIFIED** (AGENTS.md §2, criterion 2/3 by the judgement of note 77 §5), **not PROVED**.
* **Computation:** after relabelling, 9 canonical cases and 259,111 canonical blocks (catalog B, generated independently of catalog A). Two independent engines with exact arithmetic (Engine A: certified intervals + GMP Bareiss; Engine B: exact Farkas certificates + GMP DFS) give 0 solutions on every block; Engine A `cap=0`. Final SHA-256 manifest: 83 entries, all OK. Logs: `proofs/z2_kne_catB_audit/`.
* **Lean, PROVED (choice-free), axioms `[propext, Quot.sound]`:** the reduction (`Z2KNonEmptyReduction`), every residual with K ≠ ∅ is a relabelling into one of the 9 cases (`Z2KNonEmptyGlue.exists_canonical_case9`), the Stab actions (`Z2KNonEmptyStab.stab_transform`), the row rules (`Z2KNonEmptyRules`). Hook `Z2KNonEmptyHook`: `noKEdge_of_cases9` and `noInvolution_of_noKEdge_cnfKE` (hZ2 from `NoKEdge` and the 12 K = ∅ subcase CNFs), as implications. So hZ2 reduces to `NoKEdge` (COMPUTATIONALLY VERIFIED) and r00 (PENDING).
* **Not in Lean:** the block catalog, the Farkas certificates and the Stage 2 search. **Planned:** an attempt to make `NoKEdge` **PROVED** by kernel-checking these three pieces, starting with a local pilot that measures the kernel cost on one catalog slice and one surviving block. Not started.

### 2.7 Structural Modules & 16-Direction Audit (28–29 November 2026, Note 78)
* **16-direction audit (`docs/hz2_paths/78_r00_16directions_audit.md`):** 12 non-§8 directions and 4 lattice (§8) directions were audited on `r00` ($K = \emptyset$) and `hZ2`. None closes `r00` or `hZ2`; both remain **PENDING**.
* **Integrated Lean 4 modules (0 `sorry`, independently verified):**
  * `Conway/Z2TTSGrid.lean`: $m = 7$ triangle tight-set law and 3×3 grid perfection (`conway_grid_perfect` bridged to `ConwayAdj`, **PROVED (classical)** `[propext, Classical.choice, Quot.sound]`; 9 supporting theorems **PROVED (choice-free)**, `[propext, Quot.sound]` or no axioms).
  * `Conway/Z2ApexCycle.lean`: apex partner avoidance `conway_apex_partner_avoids`, `mate_not_apex_sys`, $m = 7$ saturation `t7_m7`, and odd-cycle parity mod 8 `c8_m7_odd` (16 theorems **PROVED (choice-free)**, none / `[propext]` / `[propext, Quot.sound]`).
  * `Conway/Z2MateBase.lean`: $T_{\text{mate}}$ base blocks (`X_B`, `Z_B`, `Y_B`) on `QuotientSystem`, mod-4 $K$-blindness, cycle sign $(-1)^\ell$, and $m = 7$ mate-odd multiplicity bounds `m7_d3_ge`, `m7_d4_ge` (16 theorems **PROVED (choice-free)**, `[propext, Quot.sound]`).
  * `ConwayLattice/ConwayLattice/Order2Frame.lean`: rank-22 odd eigenlattice $N$ and exact duality $N^* = L = \ker_{\mathbb{Z}}(C+4I)$ (`Mp_sys_sq`, `frame_gram_sys`, `dual_eq_eig_sys`), characteristic norm congruence $B(w, w) \equiv 2 \pmod 8$ (`char_norm_sys_mod8`) directly on `QuotientSystem`, and the tight $t = 7$ biplane polarity lemma `no_polarity_le_one` (**PROVED (classical)**, `[propext, Classical.choice, Quot.sound]`), plus 8 finite arithmetic kernels for Theorem R ($d = 2$, $K_2 = \sqrt{7}\mathbb{Z}^2$, `no_root_in_K`, `root_ab_bound`, **PROVED (choice-free)**). Passing to $d = 2$ and Borcherds' 156 odd unimodular lattices cites van der Blij, Conway–Sloane oddity, and Borcherds (1985), which are not formalized in Lean.
* **Discredited historical reports:** `proofs/borcherds_lattices/audit_report.md`, `proofs/z2_h8/audit_report.md`, and `proofs/z2_h10/audit_report.md` carry explicit `INVALID / DISCREDITED` caution banners (wrong rank 24 vs 22, wrong odd-lattice count 132 vs 156, and vacuous 3-regular $k_e \in \{8, 10\} > 7$ CNFs).

### 2.8 `r00` D1 Reduction, 7-Adic Oddity, `M_sS` Exact Square, and `W15` Hasse–Witt / Reciprocity (3–5 December 2026, Notes 79–84)
* **D1 reduction & combinatorial cuts (`Conway/Z2D1Reduction.lean`, `Conway/Z2R00CombCuts.lean`, `ConwayLattice/ConwayLattice/FC99Bridge.lean`, Note 80):** 112 **PROVED (choice-free)** theorems (`L3–L5`, `sym_d1`, line-type hierarchy `star < single_arc < kneser0_C4 < kneser0_noC4`), plus `FC99Bridge` (**PROVED (classical)**).
* **7-adic oddity / Milgram / van der Blij (`ConwayLattice/ConwayLattice/{QuadraticGaussSumSign,VanDerBlij,DiscriminantGroupMilgram,R13Oddity,R13QuadSumF7,R13Bridge,R13Downstream}.lean`, Note 81):** **PROVED (classical)** `[propext, Classical.choice, Quot.sound]`: unconditional `r13_of_quotientSystem`, `R13+Leg`, `Leg49`, `Rank2_49`, and `Val7_Odd` on `QuotientSystem Q S`.
* **Rational-projection squares, `M_sS` exact square, and end-to-end `W15` Hasse–Witt / Hilbert reciprocity (Notes 82–84; 8 promoted modules, 151 public declarations, 0 `sorry`, 0 warnings):**
  * `ConwayLattice/ConwayLattice/Corank0SqBridge.lean` (16 decls, **PROVED (classical)**): prime-to-$\lambda$ square and mate-pair Sylvester laws (`Corank0_Sq`, `Sylvester2_Mate`).
  * `ConwayLattice/ConwayLattice/MsSExactSquare.lean` (13 decls, **PROVED (classical)**): every $15\times 15$ principal minor of $M_{sS}$ is an exact integer square (`msS_minor_eq`, `msS_minor_isSquare`, `sylvester2_mate_M_sS_exact_sq`).
  * `ConwayLattice/ConwayLattice/MsSHasse2Adic.lean` + `MsSHasseW15Bridge.lean` (20 decls, **PROVED (classical)**): 2-adic odd unimodular diagonalisation, `hasse2_eq_neg_one`, and rational congruence for corank 0 (`pivot15_hasW15Data`) and corank 1 (`exists_pivot15_extension`, `pivot14_hasW15Data`).
  * `ConwayLattice/ConwayLattice/{BareissTelescoping,HasseWittInvariance,HilbertReciprocity,HilbertReciprocityW15}.lean` (102 decls: 4 **PROVED (choice-free)**, 98 **PROVED (classical)**): Bareiss leading-minor diagonalisation, explicit Serre `hilbertSym`, Witt chain equivalence (`chainEquiv_iff_isCongr`), rational-congruence Hasse–Witt invariance (`hasse_congr_eq`), Hilbert reciprocity (`hilbert_reciprocity`), and direct bridge from `QuotientSystem Q S` to the exact Bareiss-telescoped `W15` Hasse equations at **every prime $p$** (`pivot15_leadingMinors_hasse`, `pivot14_leadingMinors_hasse`).
* **Exploratory clean-room search & closed non-search dead ends (Notes 83–84, EXPLORED):** `engine2_d1_v5` (exact GMP, 0 FP, Gate 0 55,737/55,737 vs `qf.py`, 24/24 `cal24` blocks 0 survivors, $46.3\times$ fewer nodes on `star` + `single_arc` vs `omarchy` `engine1_d1_gcc`; corank-2 rank-13 cut has an auditable hand proof, Lean formalization PENDING). Bounded probes of `openai/math` Families `266a` (level-4 coupled $(Q,S)$ moment/PSD) and `173` (symbolic/Edmonds rank) are closed as dead ends. `r00`, `hZ2`, and `3K_2` remain **PENDING**.

### 2.9 `r00` (K = ∅) COMPUTATIONALLY VERIFIED (10 December 2026, Note 85)
* **Claim `NoR00Line0Min`:** no `QuotientSystem Q S` with `KEmptyQ Q` whose line 0 has minimal `lineTier`. **COMPUTATIONALLY VERIFIED**, not PROVED. All five criteria of AGENTS.md §2 have evidence on disk (`docs/hz2_paths/85_r00_computational_verification.md`, bundle `proofs/z2_r00_cv/`, master `SHA256SUMS.txt` with 273 entries, 273/273 OK).
* **Two engines:** Run 2 (`engine2_d1_v5b`) covers 2,848/2,848 blocks; Run 1 (`engine1_d1_v2` Part A, 462 blocks, and `engine1_d1_v3` Part B, 2,386 blocks) covers the same 2,848. Both find 0 survivors, and the cross-pool verifier reports `FULL_2848_AUDIT_STATUS PASS`. Criterion 2 rests on a judgement: 542 blocks differ at depth 3 only, where Engine 1 keeps extra leaves with no children. Depths 4–7 and the per-block verdict agree exactly.
* **Lean hooks**, PROVED as implications: `Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min` (choice-free, `[propext, Quot.sound]`) and `R00GrandHook.conway_aut_trivial_of_noKEdge_noR00Line0Min` (classical, `[propext, Classical.choice, Quot.sound]`). Stage 3 (comparator, nanoda and the Lean kernel in landrun, on omarchy) accepts every declaration of the 11 modules under exact axiom allowlists.
* **Consequence:** hZ2 and $\mathrm{Aut}(G) = \{1\}$ are COMPUTATIONALLY VERIFIED, not PROVED. Formal PROVED requires `NoKEdge` and `r00` certified in Lean or with DRAT. The existence of the 99-graph remains open.

### 2.10 Modules Added on 13 December 2026
The axiom sets below were printed with `#print axioms` on 13 December 2026. None of these results excludes a graph or changes the status of hZ2.

* **`Conway/Z84Symmetry.lean`, `conway_exists_iff_branch11`:** a Conway adjacency matrix exists iff some 84-vertex residual exists whose matching on the first fiber is one of 11 canonical forms (reduction by $C_2 \wr S_7$). **PROVED** (choice-free), axioms `[propext, Quot.sound]`. It is an equivalence; none of the 11 branches is excluded.
* **`Conway/Z2SymDAG.lean`, `dag_kill`, `none_of_dag`, `none_of_dag_pure`:** soundness of chunked DAG symmetry certificates with bit-packed cubes. **PROVED** (choice-free) as implications, axioms `[propext, Quot.sound]`. The leaf refutations are hypotheses, and no other module uses it yet.
* **`ConwayLattice/ConwayLattice/Full99MilgramW44.lean`:** necessary conditions on every `ConwayAdj A`, with no automorphism hypothesis: $b = \mathrm{rank}_{\mathbb{F}_7}(3I - A)$ on $\mathbf{1}^\perp$ is even with $2 \le b \le 42$ (`full99_double_sided_milgram`), and the Gram determinant and Hasse invariants of the rank-44 eigenlattice are fixed (`full99_eigenlattice_w44`, `full99_pivot44_det_isSquare`, `full99_pivot44_leadingMinors_hasse`). **PROVED** (classical), axioms `[propext, Classical.choice, Quot.sound]`.

### 2.11 Research Log
* `docs/hz2_paths/01`–`85`: the hZ2 research log (notes 01–14 on twin property, controls, Theorem P/P′; notes 54, 75–77 on K-types and universal $K \ne \emptyset$; notes 78–84 on the 16-direction audit, Batch 5, D1 reduction, `M1–M9` 7-adic formalization, `Corank0_Sq`/`MsSExactSquare`, and the `W15` Hilbert/Hasse–Witt Lean chain + `engine2_d1_v4`/`v5`). Probes: `scripts/z2_*.py`; control graphs: `data/controls/`. Exploratory solver results are **EXPLORED**.

---

## 3. Results Added on 21 October 2026: No Fixed-Point-Free Automorphism of Order 3

* **Theorem `Matrix99.conway_no_z3_fpf` (`ConwayLattice/Bridge.lean`):** No Conway adjacency matrix has a fixed-point-free automorphism of order 3:
  $$\neg \exists A, g, \quad \mathrm{ConwayAdj}(A) \land \mathrm{IsZ3FpfAutomorphism}(A, g)$$
  * **Status:** **PROVED** (classical). Axioms: `[propext, Classical.choice, Quot.sound]`.
  * **Mathematical basis:** the discriminant obstruction of Djematene [1]. Let $Q$ be the $33 \times 33$ orbit matrix and $M = \sum_s \omega^s A_s$ its Eisenstein twist. Let $L = \ker_{\mathbb{Z}}(Q - 3I)$ and $L' = \ker_{\mathbb{Z}[\omega]}(M - 3I)$. The discriminant of $L$ is $\equiv 2 \pmod 3$ (11 divides it to an odd power). The discriminant of $L'$ is a power of 7, so it is $\equiv 1 \pmod 3$. Reduction modulo $1 - \omega$ forces the two discriminants to agree modulo 3. Contradiction. No SAT solver is used.
* **Theorem `ConwayLattice.no_QMData` (`ConwayLattice/Discriminant.lean`):** the matrix form of the obstruction. **PROVED** (classical).
* **Theorem `Matrix99.noZ3FpfT6_holds`:** the $t = 6$ branch (`NoZ3FpfT6`). **PROVED** (classical). hT6 and hT27 are no longer needed.
* **Supporting modules:** `ConwayLattice/Eisenstein.lean` ($\mathbb{Z}[\omega]$ as a Euclidean domain, reduction $\rho : \mathbb{Z}[\omega] \to \mathbb{F}_3$), `ConwayLattice/SatKernel.lean` (kernel bases with integral left inverses over a principal ideal domain), `ConwayLattice/Gram.lean` (Gram determinant lemmas).
* **Prerequisite:** `Conway/Matrix.lean` declared `Function.Bijective` and a root `f^[n]` notation that clash with Mathlib. They are now `Function.CBijective` and the notation `conwayIterNotation`. All 539 `Conway` modules were rebuilt; their axiom sets did not change.
* **Theorem `Matrix99.conway_no_z3_fixed3` (`ConwayLattice/Fixed3Bridge.lean`):** No Conway adjacency matrix has an automorphism of order 3 with exactly three fixed points. **PROVED** (classical). Axioms: `[propext, Classical.choice, Quot.sound]`.
  * **Mathematical basis:** the weighted form of the same obstruction [1]. The $35 \times 35$ quotient $\tilde A = \begin{pmatrix} Q & a \\ 3a^{\mathsf T} & J_3 - I_3 \end{pmatrix}$ is self-adjoint for the weights $(3, \dots, 3, 1, 1, 1)$. The fixed coordinates of $\ker_{\mathbb{Z}}(\tilde A - 3I)$ are divisible by 3, the weighted discriminant is $\equiv 2 \pmod 3$ by the 11-adic gluing, and $\equiv 1 \pmod 3$ by comparison with the Eisenstein lattice of the 32 free orbits.
  * **Modules:** `ConwayLattice/Fixed3Disc.lean` (`Fx3.no_Fx3Data`), `ConwayLattice/Fixed3Bridge.lean` (orbit bijection $\mathrm{Fin}\,3 \oplus (\mathrm{Fin}\,32 \times \mathrm{Fin}\,3) \simeq \mathrm{Fin}\,99$, equations, triangle of fixed points).
* **Theorem `Matrix99.conway_aut_trivial_of_hZ2_hP11`:** $\mathrm{Aut}(G) = \{1\}$ given hZ2 and hP11. hF3, hT6 and hT27 are no longer needed.
* **Caution:** the argument in [1] is a preprint that has not been refereed. The Lean kernel checks every step of the formalization. Details: `docs/hT6_discriminant_route.md`.

---

## 4. Results Added on 18 October 2026

### 4.1 The Twin Obstruction (`Conway/Z2NoTwin.lean`)
* **Theorem `noTwin`:** No flip-invariant Conway residual matrix has the twin property:
  $$\neg \exists X \in \{0, 1\}^{84 \times 84}, \quad \mathrm{FlipConway}(X) \land \mathrm{Twin}(X)$$
  * **Status:** **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
  * **Mathematical basis:** Derived from edge-pair saturation at $k = 14$, triangle closure in equation $(U)$, and a parity obstruction on complementary edge-pairs in $E_3 \dots E_6$ ($3 \ne \text{even}$).
* **Theorem `noInvolution_iff_case10`:** Formally proves:
  $$hZ2 \iff (\text{Case 1 is empty}) \land (\text{Case 0 is empty})$$
* **Impact on search:** Case 2 is completely eliminated. The three subcases that timed out at 12 hours (`Z2_c2_s2`, `Z2_c2_s6`, `Z2_c2_s45`) are bypassed.
* **Theorem `noInvolution_of_cnf12` (`Conway/Z2TwinBridge.lean`):** Reduces $hZ2$ to strictly 12 level-2 CNF refutations (`remainingSubcases10`):
  - Case 1: `Z2_c1_s{3, 4, 24, 25, 26, 44, 60}` (7 instances).
  - Case 0: `Z2_c0_s{2, 6, 45, 46, 72}` (5 instances).
  - Four instances are excluded directly in the kernel by partner-orbit uniqueness (`Z2PartnerStructure.lean`).

### 4.2 42-Orbit Quotient Algebra (`Conway/Z2Quotient.lean`)
* Formalizes the 42-orbit quotient system under an involution:
  - Even quotient equation: $(U) \;\; Q^2 + Q + M_q = 12I + 4J$.
  - Row degree equation: $(Ue) \;\; \sum_{O': i \in e(O')} Q[O, O'] = 4 - 2[i \in e(O)]$.
  - Odd quotient equation: $(S) \;\; \Sigma^2 + \Sigma = 12I - G$.
  - Odd sum equation: $(So) \;\; \sum g_i = 0$.
* Proves 53 kernel-audited theorems (`QuotientSystem`) with axioms `[propext, Quot.sound]`.

### 4.3 Cube-and-Conquer Soundness (`Conway/CnfCube.lean`)
* Proves `ConwayCNF.unsat_of_cubes`: a decision tree with valid split variables refutes a CNF formula if and only if each leaf formula (base CNF + cube units) is refuted.
* **Status:** **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
* Provides formal verification for tree-based SAT decomposition in Lean 4.

---

## 5. Strict Five-State Taxonomy

Every result in this project conforms to the five-state taxonomy defined in `AGENTS.md` (amended 2026-11-20):

1. **PROVED:**
   - In Lean 4: Requires 0 `sorry`, 0 `sorryAx`, and `#print axioms` showing a subset of `[propext, Quot.sound]` (choice-free) or `[propext, Classical.choice, Quot.sound]` (classical).
   - In SAT: Requires solver log ending in `s UNSATISFIABLE` or `s SATISFIABLE`, and the DRAT proof verified by `drat-trim` returning `s VERIFIED`.
2. **COMPUTATIONALLY VERIFIED:**
   - The peer-reviewed computer-assisted proof standard, kept distinct from formal PROVED. It needs all five criteria of `AGENTS.md` §2: exact or certified-interval arithmetic, two independent implementations that agree exhaustively, an audited reduction with independently regenerated instances, positive and negative controls, and full on-disk reproducibility. Missing any one leaves the result EXPLORED.
3. **COMPILED:**
   - Code that compiles cleanly with `lake build`, but depends on unproved premises or external hypotheses.
   - Python encoders that pass deterministic unit test suites (`tests/test_canonical_sat_compilers.py`).
4. **EXPLORED:**
   - SAT searches interrupted by timeout/SIGTERM or currently running.
   - `#eval` checks in Lean and exploratory Python/SMT scripts without certified resolution proofs.
   - Exhaustive computational searches that miss a criterion of COMPUTATIONALLY VERIFIED.
5. **PENDING:**
   - Open mathematical hypotheses or unrefuted instances (for example, the existence of the graph).

---

## 6. High-Performance Computing Status (Remote Compute Cluster)

Hardware: 16 physical cores, 32 GB RAM, NVIDIA GPU.

Since 21 October 2026, no hT6, hT27 or hF3 search is needed for the classification (Section 3). The list below is the state of 18 October 2026, kept as a record.

### Searches Running on 18 October 2026, 14:15 CEST (historical record)
* **`fixed3_nf_lean_20261017` (hF3):** Kissat, ParaFROST GPU, and CaDiCaL running on `fixed3_nf.cnf` (48 h budget, running 26+ h). Status: **EXPLORED**.
* **`t6s_lean_20261017` (hT6):** CaDiCaL running on 6 cases: $(0,0), (1,1), (2,2), (3,1), (3,3), (4,0)$ (48 h budget, running 23+ h). Status: **EXPLORED**.
* **`t6s_triage_20261018` (hT6):** CaDiCaL running on the 5 remaining cases: $(4,2), (4,4), (5,1), (5,3), (5,5)$ (6 h triage budget, started 14:15 CEST). Status: **EXPLORED**.

### Completed Validations
* **`proofs/z3_fpf_t6s/` (hT6):** Case $(2, 0)$ solved `s UNSATISFIABLE` by CaDiCaL in 37 seconds. Proof verified `s VERIFIED` by `drat-trim`. Lifted to kernel theorem `T6P.no_case_2_0`.
* **`proofs/z2_cubes/` (hZ2):** Cube leaf `A2_0037` solved `s UNSATISFIABLE` by CaDiCaL in 4 seconds. Proof verified `s VERIFIED` by `drat-trim` (444 core clauses).

---

## 7. Verification Commands

All Lean commands execute with Lean 4 toolchain `leanprover/lean4:v4.33.1`.

### Kernel Verification of Lean Modules
Execute each build command sequentially:

```bash
# Verify the root library and ensure zero duplicate symbols
lake env lean Conway.lean

# Verify the master classification theorem and print axioms
lake build Conway.GrandClassification

# Verify individual modules
lake build Conway.Z2NoTwin
lake build Conway.Z2Quotient
lake build Conway.Z2TwinBridge
lake build Conway.Z2Cases3
lake build Conway.CnfCube
lake build Conway.Z2TwoTwin
lake build Conway.Z2NoTwinEdge       # Theorem P; prints the axioms of noTwinEdge
lake build Conway.TestZ2NoTwinEdge
lake build Conway.Z2Q0Deg3           # S1 and Theorem P′
lake build Conway.TestZ2Q0Deg3
lake build Conway.Z2TTSGrid          # m = 7 TTS & 3×3 grid perfection
lake build Conway.Z2ApexCycle        # apex avoidance, T7, C8 mod 8
lake build Conway.Z2MateBase         # T_mate base blocks, m = 7 bounds
lake build Conway.Z84Symmetry        # 11-branch reduction; prints axioms
lake build Conway.Z2SymDAG           # DAG symmetry certificates; prints axioms
```

### Mathlib Subproject (`ConwayLattice/`)
Build the `Conway` library first, then:

```bash
cd ConwayLattice
lake build                                            # all ConwayLattice modules
lake env lean ConwayLattice/Discriminant.lean         # prints the axioms of no_QMData
lake env lean ConwayLattice/GrandClassificationDisc.lean
lake build ConwayLattice.Order2Frame                  # rank-22 odd frame & d = 2 kernels
lake build ConwayLattice.GrandClassificationOrder11   # classification from hZ2 alone; prints axioms
lake build ConwayLattice.Full99MilgramW44             # global rank-44 lattice conditions; prints axioms
```

The order-11 certificate under `Conway/Z11Kernel/` is built one module per `lake build`, children first (build order written by `scripts/gen_z11_kernel.py`). If the Z7 oleans are stale, rebuild the Z7 modules one heavy target at a time before the last command: Lake runs stale independent modules in parallel, and that exhausted the memory of a 16 GB machine.

### Deterministic Test Suites
Execute the Python verification tests:

```bash
# Structural and constant regression tests
python3 -m pytest tests/test_z84_constants.py -q

# Grand classification axiom regression test
python3 -m pytest tests/test_grand_classification_axioms.py -q

# Level-3 cube exporter for hZ2
python3 -m pytest tests/test_z2_cubes_level3.py -q
```

---

## 8. Repository Layout

* `Conway/`: Core Lean 4 formalization.
  * `GrandClassification.lean`: Master conditional classification theorem.
  * `Z2NoTwin.lean`: Formal proof of the all-twin obstruction (`noTwin`).
  * `Z2Quotient.lean`: 42-orbit signed quotient system.
  * `Z2TwinBridge.lean`: 12-CNF and 13-CNF master reduction bridges.
  * `Z2Cases3.lean`: Third-level normal-form decomposition.
  * `Z2TwoTwin.lean`: No two quotient-twin edges (`noTwoTwin`).
  * `Z2NoTwinEdge.lean`: No twin matching edge (Theorem P, `noTwinEdge`) and the reduction of hZ2 to case q0.
  * `Z2Q0Deg3.lean`: S1 (`sB_oneK`), Theorem P′ (`noKDeg3`), and the reduction `noInvolution_iff_kdeg2`.
  * `Z2Cubes12.lean`, `Z2CubesLevel3.lean`: Cube trees for the 12 remaining hZ2 subcases.
  * `Z2SymTree.lean`, `Z2R07Sym*.lean`: Symmetry-folded cube trees; K-type r07 bridge.
  * `Z2SymCert.lean`, `Z2R06Cert*.lean`, `Z2R06R07Hook.lean`: Levelled symmetry certificates; K-type r06 bridge; hZ2 hook without r06 and r07.
  * `Z2KNonEmptyData.lean`, `Z2KNonEmptyReduction.lean`, `Z2KNonEmptyGlue.lean`, `Z2KNonEmptyStab.lean`, `Z2KNonEmptyRules.lean`, `Z2R02Reduction.lean`, `Z2R03Reduction.lean`, `Z2CppBridge.lean`, `Z2NoIsoTheory.lean`: K ≠ ∅ reduction to 9 canonical cases and search rules.
  * `Z2KNonEmptyHook.lean`: hZ2 from `NoKEdge` and the K = ∅ subcase CNFs.
  * `Z2TTSGrid.lean`, `Z2ApexCycle.lean`, `Z2MateBase.lean`: Note 78 structural theorems (3×3 grid perfection, apex partner avoidance & C8 mod 8, $T_{\text{mate}}$ base blocks & $m = 7$ multiplicity bounds).
  * `Z2QuotientEven.lean`, `Z2QuotientMate.lean`, `Z2QuotientMod7.lean`, `Z2QuotientSpectrum.lean`: Identities of the 42-orbit quotient.
  * `CnfCube.lean`: Soundness of Cube-and-Conquer in Lean 4.
  * `Z7FinalClosure.lean`: Kernel proof of order-7 automorphism nonexistence.
  * `Z11Kernel.lean`, `Z11Kernel/` (8809 modules), `Z11KernelHit.lean`, `Z11KernelRow0.lean`: Kernel exclusion of order 11 (search, certificate, bridge, positive control).
  * `InvolutionFixed.lean`: Formal proof that involutions have exactly one fixed point.
* `ConwayLattice/`: Mathlib subproject (requires `conway` at `..`).
  * `Discriminant.lean`: The discriminant obstruction (`no_QMData`).
  * `Bridge.lean`: From the group-ring frame to $(Q, M)$; `conway_no_z3_fpf`.
  * `Fixed3Disc.lean`, `Fixed3Bridge.lean`: Three fixed points (`conway_no_z3_fixed3`).
  * `GrandClassificationDisc.lean`: Classification with hZ2 and hP11 only.
  * `GrandClassificationOrder11.lean`: Classification with hZ2 only (`conway_aut_trivial_of_hZ2`).
  * `Order2Frame.lean`: Rank-22 odd eigenlattice $N$, duality $N^* = L$, $B(w, w) \equiv 2 \pmod 8$, `no_polarity_le_one`, and Theorem-R $d = 2$ arithmetic kernels.
  * `Eisenstein.lean`, `SatKernel.lean`, `Gram.lean`: Supporting algebra.
* `proofs/`: Verified SAT certificates, logs, and core decoders.
  * `z11_order11/`: DRAT certificate for $hP11$ (independent evidence; order 11 is now excluded in the kernel).
  * `z3_fpf_t27/`: DRAT certificates for $hT27$.
  * `z3_fpf_t6s/`: DRAT certificate for $hT6$ case $(2, 0)$ (historical).
  * `z2_cubes/`: Cube manifests and certificate logs for $Z_2$.
* `scripts/`: Verification scripts, DIMACS exporters, and cluster monitors.
* `data/controls/`: srg(243, 22, 1, 2) control graphs for the hZ2 screens (third-party copies; see `PROVENANCE.md`).
* `docs/`: Technical reports, mathematical proofs, and literature audits.
  * `docs/hT6_discriminant_route.md`: The discriminant route and its formalization.
  * `docs/hz2_paths/`: hZ2 research log (notes 01–85; note 77: K ≠ ∅ dossier; note 85: `r00`; both COMPUTATIONALLY VERIFIED).
  * `docs/hZ2_plan.md`: Plan to close hZ2 (21 October 2026).
  * `docs/audit_directive_20261018.md`: Integration directive for October 18 work.
  * `docs/hZ2_literature.md`: Exhaustive audit of published literature on involutions.
  * `docs/hZ2_verification.md`: Independent verification log by Track F.

---

## 9. References

BibTeX: [`docs/references.bib`](docs/references.bib). Each entry carries a comment that says why it is cited and which part of the repository depends on it.

1. D. Djematene. *Strongly regular graphs: the automorphism group of a Conway 99-graph, new graphs with parameters (243,22,1,2), and a 2-adic feasibility condition.* Preprint, Zenodo, v1.0, 11 October 2026. doi:10.5281/zenodo.23305123. Contains the manuscript *Le graphe de Conway srg(99,14,1,2) n'a pas d'automorphisme d'ordre 3*. Not refereed.
2. M. Behbahani, C. Lam. *Strongly regular graphs with non-trivial automorphisms.* Discrete Mathematics 311(2–3) (2011), 132–144. doi:10.1016/j.disc.2010.10.005.
3. A. A. Makhnev, I. M. Minakova. *On automorphisms of strongly regular graphs with parameters λ = 1, μ = 2.* Discrete Mathematics and Applications 14(2) (2004), 201–210. doi:10.1515/156939204872374.
4. P. G. Cesarz, A. J. Woldar. *On the automorphism group of a putative Conway 99-graph.* Algebraic Combinatorics 8(2) (2025), 379–398. doi:10.5802/alco.418. arXiv:2308.02978.
5. Y. Ishida. *No involutions in the missing Moore graph.* arXiv:2606.29183 (v2, 2026). Proposition 8.7 (Section 8.4) treats automorphisms of order 3 of a Conway 99-graph.
6. A. Thakkar, S. Severini. *A Forced-Structure Reduction and Verifiable Bounds for Conway's 99-Graph.* arXiv:2608.11211 (v2, 2026).
7. The mathlib Community. *The Lean mathematical library.* Proceedings of CPP 2020, 367–381. doi:10.1145/3372885.3373824.
8. L. de Moura, S. Ullrich. *The Lean 4 Theorem Prover and Programming Language.* CADE-28, LNCS (2021), 625–635. doi:10.1007/978-3-030-79876-5_37.
9. Anthropic. *formal-math: Formalized mathematical results and verification scripts in Lean 4.* GitHub repository, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (2 December 2026), https://github.com/anthropics/formal-math (Apache-2.0). Source of the Palomar-style dual-kernel verification harness (`.github/scripts/comparator-check.sh`: `comparator` + `lean4export` + `nanoda_bin` + `landrun`) and the `Lean.RArray` Farkas certificate pattern (`CryptoMeta/Farkas.lean`).

---

## 10. How to Cite

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25162876.svg)](https://doi.org/10.5281/zenodo.25162876)

Citation metadata is in [`CITATION.cff`](CITATION.cff).

- **All versions (concept DOI):** `10.5281/zenodo.25162876` (<https://doi.org/10.5281/zenodo.25162876>)
- **Release `v1.1.0`:** `10.5281/zenodo.25162877` (<https://doi.org/10.5281/zenodo.25162877>)

Please cite the specific release DOI you used, preserve the verification states (`PROVED`, `COMPUTATIONALLY VERIFIED`) as given here, and note that the existence of `srg(99, 14, 1, 2)` remains open.

---

## 11. License and Attribution

* This repository is licensed under the [Apache License 2.0](LICENSE).
* Mathematical and formal results conform strictly to the epistemological directives of `AGENTS.md`.
