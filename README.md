# Conway's 99-Graph Problem: Formalization and Symmetry-Restricted Search

**Author:** Antonio Machuca — Universidad Rey Juan Carlos, Madrid, Spain  
**Contact:** [am.machuca.2023@alumnos.urjc.es](mailto:am.machuca.2023@alumnos.urjc.es) / [contactoantoniomachuca@gmail.com](mailto:contactoantoniomachuca@gmail.com)  
**Repository HEAD:** `dbd68b6` (branch `feat/aut-trivial-reduction`)  
**Documentation Date:** 18 October 2026  

---

## 1. Project Overview and Status

This repository contains a formalization in Lean 4 and verified computational searches for a strongly regular graph with parameters $(99, 14, 1, 2)$ (Conway's 99-graph problem).

The existence problem of the graph remains **open**.

The primary formal reduction is `Matrix99.conway_aut_trivial_of_hypotheses` in `Conway/GrandClassification.lean`. The theorem states:

> Every automorphism of a graph matrix $A$ that satisfies `ConwayAdj A` is the identity ($\mathrm{Aut}(G) = \{1\}$).

This theorem is **COMPILED** as a conditional deduction in Lean 4. It depends on five specific hypotheses:

$$\mathrm{hLit} \land \mathrm{hP11} \land \mathrm{hT27} \land \mathrm{hZ2} \land \mathrm{hF3} \land \mathrm{hT6} \implies \mathrm{Aut}(G) = \{1\}$$

All proofs in `Conway/GrandClassification.lean` and its imported modules contain **0 `sorry`** and **0 `sorryAx`**. The kernel verification uses exclusively the foundational axioms `[propext, Quot.sound]`.

### Operational Status of the Hypotheses

| Hypothesis | Mathematical Description | Status | Validation Scope |
|---|---|---|---|
| **hLit** | Literature restrictions on prime orders $p \notin \{2, 3\}$ and fixed points | **PROVED** (choice-free) | Fully formalized in Lean 4 kernel (`conway_literature_bounds`). Axioms: `[propext, Quot.sound]`. |
| **hP11** | No fixed-point-free automorphism of order 11 | **PROVED** (CNF scope) | Lean-exported $9 \times 9$ orbit matrix CNF (`cnfZ11`). Verified `s UNSATISFIABLE` by CaDiCaL and Kissat; DRAT proof verified by `drat-trim`. |
| **hT27** | No fixed-point-free automorphism of order 3 with trace $T = 27$ | **PROVED** (CNF scope) | Six Lean-exported CNFs (`cnfB 6/7/8/9/11`, `cnfS10`). Verified `s UNSATISFIABLE` by CaDiCaL; DRAT proof verified by `drat-trim`. |
| **hZ2** | No involution with one fixed point | **PENDING** | Reduced to 12 CNF instances on 18 October 2026 (`noInvolution_of_cnf12`). Case 2 is eliminated in the kernel by `noTwin`. |
| **hF3** | No automorphism of order 3 with three fixed points | **PENDING** | 24 representative CNFs (`cnfCase r`) and normal-form CNF (`cnfFixed3NF`). Active solver runs on cluster. |
| **hT6** | No fixed-point-free automorphism of order 3 with trace $T = 6$ | **PENDING** | 11 remaining $\sigma$ cases of `cnfT6S n b`. Case $(2, 0)$ is **PROVED** in kernel (`T6P.no_case_2_0`) and at CNF scope. |

---

## 2. Results Added on 18 October 2026

### 2.1 The Twin Obstruction (`Conway/Z2NoTwin.lean`)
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

### 2.2 42-Orbit Quotient Algebra (`Conway/Z2Quotient.lean`)
* Formalizes the 42-orbit quotient system under an involution:
  - Even quotient equation: $(U) \;\; Q^2 + Q + M_q = 12I + 4J$.
  - Row degree equation: $(Ue) \;\; \sum_{O': i \in e(O')} Q[O, O'] = 4 - 2[i \in e(O)]$.
  - Odd quotient equation: $(S) \;\; \Sigma^2 + \Sigma = 12I - G$.
  - Odd sum equation: $(So) \;\; \sum g_i = 0$.
* Proves 53 kernel-audited theorems (`QuotientSystem`) with axioms `[propext, Quot.sound]`.

### 2.3 Cube-and-Conquer Soundness (`Conway/CnfCube.lean`)
* Proves `ConwayCNF.unsat_of_cubes`: a decision tree with valid split variables refutes a CNF formula if and only if each leaf formula (base CNF + cube units) is refuted.
* **Status:** **PROVED** (choice-free). Axioms: `[propext, Quot.sound]`.
* Provides formal verification for tree-based SAT decomposition in Lean 4.

---

## 3. Strict Four-State Taxonomy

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
   - Open mathematical hypotheses or unrefuted instances ($hZ2$, $hF3$, $hT6$).

---

## 4. High-Performance Computing Status (Remote Compute Cluster)

Hardware: 16 physical cores, 32 GB RAM, NVIDIA GPU.

### Active Searches (as of 18 October 2026, 14:15 CEST)
* **`fixed3_nf_lean_20261017` (hF3):** Kissat, ParaFROST GPU, and CaDiCaL running on `fixed3_nf.cnf` (48 h budget, running 26+ h). Status: **EXPLORED**.
* **`t6s_lean_20261017` (hT6):** CaDiCaL running on 6 cases: $(0,0), (1,1), (2,2), (3,1), (3,3), (4,0)$ (48 h budget, running 23+ h). Status: **EXPLORED**.
* **`t6s_triage_20261018` (hT6):** CaDiCaL running on the 5 remaining cases: $(4,2), (4,4), (5,1), (5,3), (5,5)$ (6 h triage budget, started 14:15 CEST). Status: **EXPLORED**.

### Completed Validations
* **`proofs/z3_fpf_t6s/` (hT6):** Case $(2, 0)$ solved `s UNSATISFIABLE` by CaDiCaL in 37 seconds. Proof verified `s VERIFIED` by `drat-trim`. Lifted to kernel theorem `T6P.no_case_2_0`.
* **`proofs/z2_cubes/` (hZ2):** Cube leaf `A2_0037` solved `s UNSATISFIABLE` by CaDiCaL in 4 seconds. Proof verified `s VERIFIED` by `drat-trim` (444 core clauses).

---

## 5. Verification Commands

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

## 6. Repository Layout

* `Conway/`: Core Lean 4 formalization.
  * `GrandClassification.lean`: Master conditional classification theorem.
  * `Z2NoTwin.lean`: Formal proof of the all-twin obstruction (`noTwin`).
  * `Z2Quotient.lean`: 42-orbit signed quotient system.
  * `Z2TwinBridge.lean`: 12-CNF and 13-CNF master reduction bridges.
  * `Z2Cases3.lean`: Third-level normal-form decomposition.
  * `CnfCube.lean`: Soundness of Cube-and-Conquer in Lean 4.
  * `Z7FinalClosure.lean`: Kernel proof of order-7 automorphism nonexistence.
  * `InvolutionFixed.lean`: Formal proof that involutions have exactly one fixed point.
* `proofs/`: Verified SAT certificates, logs, and core decoders.
  * `z11_order11/`: DRAT certificate for $hP11$.
  * `z3_fpf_t27/`: DRAT certificates for $hT27$.
  * `z3_fpf_t6s/`: DRAT certificate for $hT6$ case $(2, 0)$.
  * `z2_cubes/`: Cube manifests and certificate logs for $Z_2$.
* `scripts/`: Verification scripts, DIMACS exporters, and cluster monitors.
* `docs/`: Technical reports, mathematical proofs, and literature audits.
  * `docs/audit_directive_20261018.md`: Integration directive for October 18 work.
  * `docs/hZ2_literature.md`: Exhaustive audit of published literature on involutions.
  * `docs/hZ2_verification.md`: Independent verification log by Track F.

---

## 7. License and Attribution

* This repository is licensed under the [Apache License 2.0](LICENSE).
* Mathematical and formal results conform strictly to the epistemological directives of `AGENTS.md`.
