# Conway's 99-Graph Problem: Formalization and Symmetry-Restricted Search

**Author:** Antonio Machuca — Universidad Rey Juan Carlos, Madrid, Spain  
**Contact:** [am.machuca.2023@alumnos.urjc.es](mailto:am.machuca.2023@alumnos.urjc.es) / [contactoantoniomachuca@gmail.com](mailto:contactoantoniomachuca@gmail.com)  
**Branch:** `feat/aut-trivial-reduction`  
**Documentation Date:** 21 October 2026  

---

## 1. Project Overview and Status

This repository contains a formalization in Lean 4 and verified computational searches for a strongly regular graph with parameters $(99, 14, 1, 2)$ (Conway's 99-graph problem).

The existence problem of the graph remains **open**.

The primary formal reduction is `Matrix99.conway_aut_trivial_of_hypotheses` in `Conway/GrandClassification.lean`. The theorem states:

> Every automorphism of a graph matrix $A$ that satisfies `ConwayAdj A` is the identity ($\mathrm{Aut}(G) = \{1\}$).

This theorem is **COMPILED** as a conditional deduction in Lean 4. It depends on five hypotheses (hLit was removed on 16 October 2026; it is now the theorem `conway_literature_bounds`):

$$\mathrm{hZ2} \land \mathrm{hP11} \land \mathrm{hF3} \land \mathrm{hT6} \land \mathrm{hT27} \implies \mathrm{Aut}(G) = \{1\}$$

Since 21 October 2026, every automorphism of order 3 is excluded by theorems (`Matrix99.conway_no_z3_fpf` and `Matrix99.conway_no_z3_fixed3`, Section 2). The variant `Matrix99.conway_aut_trivial_of_hZ2_hP11` (`ConwayLattice/GrandClassificationDisc.lean`) depends on two hypotheses only:

$$\mathrm{hZ2} \land \mathrm{hP11} \implies \mathrm{Aut}(G) = \{1\}$$

hP11 is **PROVED** at CNF scope (DRAT certificates). hZ2 is **PENDING**.

All proofs contain **0 `sorry`** and **0 `sorryAx`**. The modules in `Conway/` use only the axioms `[propext, Quot.sound]` (choice-free). The modules in `ConwayLattice/` use Mathlib and the axioms `[propext, Classical.choice, Quot.sound]` (classical).

### Operational Status of the Hypotheses

| Hypothesis | Mathematical Description | Status | Validation Scope |
|---|---|---|---|
| **hLit** | Literature restrictions on prime orders $p \notin \{2, 3\}$ and fixed points | **PROVED** (choice-free) | Fully formalized in Lean 4 kernel (`conway_literature_bounds`). Axioms: `[propext, Quot.sound]`. |
| **hP11** | No fixed-point-free automorphism of order 11 | **PROVED** (CNF scope) | Lean-exported $9 \times 9$ orbit matrix CNF (`cnfZ11`). Verified `s UNSATISFIABLE` by CaDiCaL and Kissat; DRAT proof verified by `drat-trim`. |
| **hT27** | No fixed-point-free automorphism of order 3 with trace $T = 27$ | **Not needed** (superseded) | Covered by `conway_no_z3_fpf`, **PROVED** (classical). The older route is also **PROVED** at CNF scope: six Lean-exported CNFs (`cnfB 6/7/8/9/11`, `cnfS10`), `s UNSATISFIABLE` by CaDiCaL, DRAT proofs `s VERIFIED` by `drat-trim`. |
| **hZ2** | No involution with one fixed point | **PENDING** | Reduced to 12 CNF instances on 18 October 2026 (`noInvolution_of_cnf12`). Case 2 is eliminated in the kernel by `noTwin`. |
| **hF3** | No automorphism of order 3 with three fixed points | **Not needed** (superseded) | Covered by `conway_no_z3_fixed3`, **PROVED** (classical). The SAT route (24 case CNFs, normal-form CNF) never reached a verdict. |
| **hT6** | No fixed-point-free automorphism of order 3 with trace $T = 6$ | **Not needed** (superseded) | Covered by `conway_no_z3_fpf` and `noZ3FpfT6_holds`, **PROVED** (classical). The SAT route (11 open $\sigma$ cases of `cnfT6S n b`) never reached a verdict. |

---

## 2. Results Added on 21 October 2026: No Fixed-Point-Free Automorphism of Order 3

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

## 3. Results Added on 18 October 2026

### 3.1 The Twin Obstruction (`Conway/Z2NoTwin.lean`)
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

### 3.2 42-Orbit Quotient Algebra (`Conway/Z2Quotient.lean`)
* Formalizes the 42-orbit quotient system under an involution:
  - Even quotient equation: $(U) \;\; Q^2 + Q + M_q = 12I + 4J$.
  - Row degree equation: $(Ue) \;\; \sum_{O': i \in e(O')} Q[O, O'] = 4 - 2[i \in e(O)]$.
  - Odd quotient equation: $(S) \;\; \Sigma^2 + \Sigma = 12I - G$.
  - Odd sum equation: $(So) \;\; \sum g_i = 0$.
* Proves 53 kernel-audited theorems (`QuotientSystem`) with axioms `[propext, Quot.sound]`.

### 3.3 Cube-and-Conquer Soundness (`Conway/CnfCube.lean`)
* Proves `ConwayCNF.unsat_of_cubes`: a decision tree with valid split variables refutes a CNF formula if and only if each leaf formula (base CNF + cube units) is refuted.
* **Status:** **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
* Provides formal verification for tree-based SAT decomposition in Lean 4.

---

## 4. Strict Four-State Taxonomy

Every result in this project conforms to the four-state taxonomy defined in `AGENTS.md`:

1. **PROVED:**
   - In Lean 4: Requires 0 `sorry`, 0 `sorryAx`, and `#print axioms` showing a subset of `[propext, Quot.sound]` (choice-free) or `[propext, Classical.choice, Quot.sound]` (classical).
   - In SAT: Requires solver log ending in `s UNSATISFIABLE` or `s SATISFIABLE`, and the DRAT proof verified by `drat-trim` returning `s VERIFIED`.
2. **COMPILED:**
   - Code that compiles cleanly with `lake build`, but depends on unproved premises or external hypotheses.
   - Python encoders that pass deterministic unit test suites (`tests/test_canonical_sat_compilers.py`).
3. **EXPLORED:**
   - SAT searches interrupted by timeout/SIGTERM or currently running.
   - `#eval` checks in Lean and exploratory Python/SMT scripts without certified resolution proofs.
4. **PENDING:**
   - Open mathematical hypotheses or unrefuted instances ($hZ2$).

---

## 5. High-Performance Computing Status (Remote Compute Cluster)

Hardware: 16 physical cores, 32 GB RAM, NVIDIA GPU.

Since 21 October 2026, no hT6, hT27 or hF3 search is needed for the classification (Section 2). The list below is the state of 18 October 2026, kept as a record.

### Active Searches (as of 18 October 2026, 14:15 CEST)
* **`fixed3_nf_lean_20261017` (hF3):** Kissat, ParaFROST GPU, and CaDiCaL running on `fixed3_nf.cnf` (48 h budget, running 26+ h). Status: **EXPLORED**.
* **`t6s_lean_20261017` (hT6):** CaDiCaL running on 6 cases: $(0,0), (1,1), (2,2), (3,1), (3,3), (4,0)$ (48 h budget, running 23+ h). Status: **EXPLORED**.
* **`t6s_triage_20261018` (hT6):** CaDiCaL running on the 5 remaining cases: $(4,2), (4,4), (5,1), (5,3), (5,5)$ (6 h triage budget, started 14:15 CEST). Status: **EXPLORED**.

### Completed Validations
* **`proofs/z3_fpf_t6s/` (hT6):** Case $(2, 0)$ solved `s UNSATISFIABLE` by CaDiCaL in 37 seconds. Proof verified `s VERIFIED` by `drat-trim`. Lifted to kernel theorem `T6P.no_case_2_0`.
* **`proofs/z2_cubes/` (hZ2):** Cube leaf `A2_0037` solved `s UNSATISFIABLE` by CaDiCaL in 4 seconds. Proof verified `s VERIFIED` by `drat-trim` (444 core clauses).

---

## 6. Verification Commands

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
```

### Mathlib Subproject (`ConwayLattice/`)
Build the `Conway` library first, then:

```bash
cd ConwayLattice
lake build                                            # all ConwayLattice modules
lake env lean ConwayLattice/Discriminant.lean         # prints the axioms of no_QMData
lake env lean ConwayLattice/GrandClassificationDisc.lean
```

### Deterministic Test Suites
Execute the Python verification tests:

```bash
# Structural and constant regression tests
python3 -m pytest tests/test_z84_constants.py -q

# Grand classification axiom regression test
python3 -m pytest tests/test_grand_classification_axioms.py -q
```

*Note: SAT solver execution on local macOS hardware is strictly forbidden by repository directives. All SAT runs occur on the remote compute cluster.*

---

## 7. Repository Layout

* `Conway/`: Core Lean 4 formalization.
  * `GrandClassification.lean`: Master conditional classification theorem.
  * `Z2NoTwin.lean`: Formal proof of the all-twin obstruction (`noTwin`).
  * `Z2Quotient.lean`: 42-orbit signed quotient system.
  * `Z2TwinBridge.lean`: 12-CNF and 13-CNF master reduction bridges.
  * `Z2Cases3.lean`: Third-level normal-form decomposition.
  * `CnfCube.lean`: Soundness of Cube-and-Conquer in Lean 4.
  * `Z7FinalClosure.lean`: Kernel proof of order-7 automorphism nonexistence.
  * `InvolutionFixed.lean`: Formal proof that involutions have exactly one fixed point.
* `ConwayLattice/`: Mathlib subproject (requires `conway` at `..`).
  * `Discriminant.lean`: The discriminant obstruction (`no_QMData`).
  * `Bridge.lean`: From the group-ring frame to $(Q, M)$; `conway_no_z3_fpf`.
  * `Fixed3Disc.lean`, `Fixed3Bridge.lean`: Three fixed points (`conway_no_z3_fixed3`).
  * `GrandClassificationDisc.lean`: Classification with hZ2 and hP11 only.
  * `Eisenstein.lean`, `SatKernel.lean`, `Gram.lean`: Supporting algebra.
* `proofs/`: Verified SAT certificates, logs, and core decoders.
  * `z11_order11/`: DRAT certificate for $hP11$.
  * `z3_fpf_t27/`: DRAT certificates for $hT27$.
  * `z3_fpf_t6s/`: DRAT certificate for $hT6$ case $(2, 0)$ (historical).
  * `z2_cubes/`: Cube manifests and certificate logs for $Z_2$.
* `scripts/`: Verification scripts, DIMACS exporters, and cluster monitors.
* `docs/`: Technical reports, mathematical proofs, and literature audits.
  * `docs/hT6_discriminant_route.md`: The discriminant route and its formalization.
  * `docs/audit_directive_20261018.md`: Integration directive for October 18 work.
  * `docs/hZ2_literature.md`: Exhaustive audit of published literature on involutions.
  * `docs/hZ2_verification.md`: Independent verification log by Track F.

---

## 8. References

BibTeX: [`docs/references.bib`](docs/references.bib). Each entry carries a comment that says why it is cited and which part of the repository depends on it.

1. D. Djematene. *Strongly regular graphs: the automorphism group of a Conway 99-graph, new graphs with parameters (243,22,1,2), and a 2-adic feasibility condition.* Preprint, Zenodo, v1.0, 11 October 2026. doi:10.5281/zenodo.23305123. Contains the manuscript *Le graphe de Conway srg(99,14,1,2) n'a pas d'automorphisme d'ordre 3*. Not refereed.
2. M. Behbahani, C. Lam. *Strongly regular graphs with non-trivial automorphisms.* Discrete Mathematics 311(2–3) (2011), 132–144. doi:10.1016/j.disc.2010.10.005.
3. A. A. Makhnev, I. M. Minakova. *On automorphisms of strongly regular graphs with parameters λ = 1, μ = 2.* Discrete Mathematics and Applications 14(2) (2004), 201–210. doi:10.1515/156939204872374.
4. P. G. Cesarz, A. J. Woldar. *On the automorphism group of a putative Conway 99-graph.* Algebraic Combinatorics 8(2) (2025), 379–398. doi:10.5802/alco.418. arXiv:2308.02978.
5. Y. Ishida. *No involutions in the missing Moore graph.* arXiv:2606.29183 (v2, 2026). Proposition 8.7 (Section 8.4) treats automorphisms of order 3 of a Conway 99-graph.
6. A. Thakkar, S. Severini. *A Forced-Structure Reduction and Verifiable Bounds for Conway's 99-Graph.* arXiv:2608.11211 (v2, 2026).
7. The mathlib Community. *The Lean mathematical library.* Proceedings of CPP 2020, 367–381. doi:10.1145/3372885.3373824.
8. L. de Moura, S. Ullrich. *The Lean 4 Theorem Prover and Programming Language.* CADE-28, LNCS (2021), 625–635. doi:10.1007/978-3-030-79876-5_37.

---

## 9. License and Attribution

* This repository is licensed under the [Apache License 2.0](LICENSE).
* Mathematical and formal results conform strictly to the epistemological directives of `AGENTS.md`.
