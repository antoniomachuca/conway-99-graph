# Note 68: Partial Stencil Decoupling, Certified Decision Trees, and the Spine Coverage Architecture for Hypothesis hZ2

**Date**: 2026-11-09  
**Author**: Conway-99 Teamwork Formalization Cluster  
**Working Directory**: `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`  
**Epistemological Status**: Strict four-state taxonomy (`PROVED (choice-free)`, `PROVED (classical)`, `COMPILED`, `EXPLORED`, `PENDING`) per [AGENTS.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/AGENTS.md) and [GEMINI.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/GEMINI.md).  
**Associated Deliverables**:
- Lean 4 kernel modules:
  - [Conway/Z2Quotient.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean) (`PROVED (choice-free)`, axioms `[propext, Quot.sound]`)
  - [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean) (`PROVED (choice-free)`, axioms `[propext, Quot.sound]`)
  - [Conway/Z2K5Propagator.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2K5Propagator.lean) (`PROVED (choice-free)`, axioms `[propext, Quot.sound]`) (duality lemmas PROVED (choice-free); the QuotientSystem bridges are PROVED (choice-free) only as implications whose hypothesis is equivalent to ¬∃ QuotientSystem, F2/F3)
  - [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean) (`PROVED (choice-free)`, axioms `[propext, Quot.sound]`) (duality lemmas PROVED (choice-free); the QuotientSystem bridges are PROVED (choice-free) only as implications whose hypothesis is equivalent to ¬∃ QuotientSystem, F2/F3)
  - [Conway/Z2Canonical12Closure.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Canonical12Closure.lean) (`PROVED (choice-free)` as an implication, axioms `[propext, Quot.sound]`) (hypothesis equivalent to ¬∃ QuotientSystem, F2)
- Step B development and benchmark artifacts:
  - [docs/step_b_spine_coverage_prompt.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/step_b_spine_coverage_prompt.md) (Architecture specification)
  - `scratch/test_claude_coverage.lean` (Prototype implementation; status: `EXPLORED / PENDING`)
  - `scratch/test_pure_nat.lean` (Kernel-reduction benchmark; status: `EXPLORED / PENDING`)
  - `scratch/test_nat_tree.lean` (Plain `Nat` table reduction benchmark; status: `EXPLORED / PENDING`)
- Test and analysis harnesses:
  - [scripts/analyze_petersen_kg52_bound.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/scripts/analyze_petersen_kg52_bound.py) (`EXPLORED`)
  - [tests/test_adversarial_petersen_kg52.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/tests/test_adversarial_petersen_kg52.py) (`EXPLORED`, 12 tests passing)
  - [tests/test_k5_bound_propagator.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/tests/test_k5_bound_propagator.py) (`EXPLORED`, 4 tests passing)

---

## Audit erratum (2026-11-11)

Source: `scratch/audit_20261111/AUDIT_FACTS.md` (facts F1-F13). The corrections below are applied in place in the text that follows.

1. **[F5]** The Step-B coverage tree over $b \in \{0,1,2\}^{420}$ cannot verify, because $b = 0$ (and any $b = A \cdot x$ with binary $x$) is satisfiable. With $u = v = 0$, `SatisfiesBucketSystem {Au, Av, b := 0} u v` holds, so the branch $b = 0$ of any `split_012` tree is satisfiable. Route 3 as specified is blocked. A viable coverage must restrict $b$ by proven constraints coming from the non-Kneser part of a `QuotientSystem`. This is **PENDING**.
2. **[F10]** The opening of §1.1 said "Refuting hZ2 completes...". hZ2 is to be proved, not refuted. The implication "no `QuotientSystem` implies hZ2" is proved; the converse is not. Even a Lean proof of hZ2 would leave $\mathrm{Aut}(G) = \{1\}$ conditional on the hP11 CNF certificate, which is PROVED at CNF scope only.
3. **[F1, F4]** §1.1: the system of Note 67 was modelled in Python as 420 bucket equations. It was not derived in Lean. The Lean derivation is **PENDING**.
4. **[F6]** `witness_r00_81_farkas` (§1.1 item 1, §2.3, §1.2 table) exists in `Conway/Z2Canonical12Closure.lean`, with axioms `[propext, Quot.sound]` read from the 2026-11-10 olean. Re-elaboration on 2026-11-11 under the 2 GiB wrapper stopped with `memory_limit`. The certificate refutes one sampled bucket system only and is not linked to any $(Q, S)$. The SIGKILL (137) applies to `scratch/test_pure_nat.lean` only.
5. **[F1, F2, F4]** `h_rows` is definitional: `sysB` is defined as $A \cdot x$, and the `QuotientSystem` hypothesis is unused. The theorems `mk_extract_sys_closed` and `no_quotient_system_of_mk_extract_sys_closed` are correct implications whose hypothesis is equivalent to $\neg \exists\, Q\, S$, so they reduce nothing. The matrix extraction bridges are therefore not extractions from $U_e$ or $S_o$. A non-tautological `h_rows` is **PENDING**.
6. **[F9, F13]** The two-round $K_5$ propagator, the corpus audit and the Petersen suites are **EXPLORED**, not COMPILED. The 1,741-skeleton corpus is a sample of the Python model. "PROVED FALSE" (Route 2) and "INSUFFICIENT ALONE" (Route 1) are not taxonomy states; they are Observed (EXPLORED). The Route 1 spectral facts are PROVED (choice-free). The table row "Step-B coverage over demand vectors alone" (Blocked, F5) is added.
7. **[F12]** The total demand of an orbit is 12 for clean rows and 20 for grid rows (note 65 §2.2). The "10 (or 12)" statement in §3.1 was wrong. The slack figures 28, 24 and 15 of 20 in §3.1 come from `scripts/analyze_petersen_kg52_bound.py` and were not re-checked in this audit.
8. §3.2 item 3 (modulo 2 and modulo 3 "consistency") was removed. The modulo 2 line is a tautology, and the modulo 3 line cites no source.
9. **[F5]** §3.3 and §4.1: the decoupling lemma is correct as algebra, but the tree it feeds is blocked by F5.
10. §5.1: `verifyTreeBool` returns `false` on `leaf_bound_violation` (§5.2), so that leaf type can never close a branch.
11. **[F5, F4]** §6.3: a new first item records the block. Items 3-6 (tree synthesis, chunking, kernel verification, master derivation) are blocked until it is done.

---

## 1. Executive Summary & Four-State Status Table

### 1.1 Executive Summary

Hypothesis $hZ_2$ states that a Conway 99-graph ($srg(99, 14, 1, 2)$) admits no involution with exactly one fixed point. Proving $hZ_2$ would complete the uniqueness argument for the trivial automorphism group $\mathrm{Aut}(G) = \{1\}$, which would remain conditional on the hP11 CNF certificate (F10). By [Conway/Z2Quotient.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean), non-existence of a 42-vertex quotient system implies $hZ_2$ (the converse is not proved, F10) [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127). In [Note 67](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/hz2_paths/67_k5_two_round_cut.md), this system was modelled in Python as 420 linear bucket demand equations (the Lean derivation is PENDING, F1, F4) over binary Kneser variables satisfying $u_e + v_e \le 1$.

This note records the theoretical foundations, audits, and Lean 4 architecture for Step B (Spine Coverage):

1. **Kernel Reduction Optimization for Step A:**  
   Earlier formalizations suffered severe memory expansion and timeout failures. Flat $O(1)$ pattern matching on plain `Nat` tables resolved AST elaborator bloat. The certificate `witness_r00_81_farkas` now exists in `Conway/Z2Canonical12Closure.lean` (chunked `decide +kernel`). Its axioms, read from the 2026-11-10 olean, are `[propext, Quot.sound]`. Re-elaborating that file on 2026-11-11 under the 2 GiB wrapper stopped with `memory_limit`, so it is not re-verified today. It refutes one sampled bucket system only and is not linked to any $(Q, S)$ (F6). The SIGKILL (137) recorded for `scratch/test_pure_nat.lean` applies to that scratch file only.

2. **Forensic Audit of Candidate Strategies for Step B:**
   - **Route 2 (Single-Orbit Local Infeasibility Alone):** **Observed (EXPLORED)**. In isolation, every single-orbit subsystem has interior slack (capacity 40 vs demand 12) and is 100% feasible ($deficit = 0.0000$). Refutation strictly requires cross-orbit zero-funnels ($b_r = 0$) on neighboring orbits with multiplier $-2$.
   - **Route 1 (Pure Spectral Constraints Alone):** **Observed (EXPLORED)**; the spectral facts themselves are PROVED (choice-free). The real spectrum of $S$ is integral ($m_3 = 20, m_{-4} = 15, m_0 = 7$) and modularly consistent. Global spectral equations cannot refute the system without entrywise box constraints ($\{-1, 0, 1\}$) and Fano gauge incidence.
   - **Route 3 (Certified Spine Coverage Tree):** **COMBINATORIAL DECOMPOSITION ROUTE**. An inductive decision tree over the demand vector $b \in \{0, 1, 2\}^{420}$ partitions the search space. **Blocked (F5)**: as specified, no tree over this space can verify, because $b = 0$ is satisfiable.

3. **The Partial Stencil Decoupling Formulation (`partialOrbitStencil`):**  
   The state space $\{0, 1, 2\}^{420}$ contains $3^{420} \approx 10^{200}$ vectors. A local integer Farkas dual vector $y \in \mathbb{Z}^{420}$ depends on at most 10 local bucket entries of orbit $O$ and $\le 16$ external zero-funnels. All remaining entries receive weight 0. The decoupling lemma implies that refuting the partial stencil refutes all $3^{394}$ extensions simultaneously. The Lean formalization of `partial_stencil_sound` is **`PENDING`**.

4. **The Inductive Decision Tree (`CoverageTree`):**  
   We specify the inductive datatype `CoverageTree`, the executable checker `verifyTreeBool`, and the soundness theorem `coverage_tree_sound`. The reduction theorems `conway_no_quotient_system_of_tree` and `conway_no_quotient_system_of_cert_list` connect the tree to the refutation of [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127). The Lean proofs of these tree soundness reductions are **`PENDING`**.

5. **Epistemological Status:**  
   The duality theorems are **`PROVED (choice-free)`**. The matrix extraction bridges are **`PROVED (choice-free)`** only as implications: `h_rows` is definitional (F1), and the Farkas hypotheses are equivalent to $\neg \exists\, Q\, S$ (F2). A non-tautological extraction is **`PENDING`** (F4). The partial stencil soundness theorem, the concrete decision tree instance, the coverage premise `h_coverage`, and hypothesis $hZ_2$ remain strictly **`PENDING`**.

---

### 1.2 Four-State Epistemological Status Table

| Result / Theorem | Description | Operational State | Verification Artifact & Axioms |
| :--- | :--- | :---: | :--- |
| `intMax`, `pairCapZ` | Constructive signed integer pair dual capacity | **`PROVED (choice-free)`** | [Conway/Z2K5Propagator.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2K5Propagator.lean), `[propext, Quot.sound]` |
| `pair_capacity_duality_int` | Single-pair duality bound $c_u u + c_v v \le \text{pairCapZ}(c_u, c_v)$ | **`PROVED (choice-free)`** | [Conway/Z2K5Propagator.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2K5Propagator.lean), `[propext, Quot.sound]` |
| `global_farkas_integer_conflict` | Dual demand exceeds total capacity implies unsat | **`PROVED (choice-free)`** | [Conway/Z2K5Propagator.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2K5Propagator.lean), `[propext, Quot.sound]` |
| `bilinear_dual_transpose_eq` | Exact duality equality $y^T (A x) = (A^T y)^T x$ for bucket systems | **`PROVED (choice-free)`** | [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean), `[propext, Quot.sound]` |
| `h_rows` | Degree equations, defined as `sysB` (not an extraction from `Ue`/`So`; F1) | PROVED (choice-free), [propext]; definitional — `sysB` is defined as A·x and the QuotientSystem hypothesis is unused; it is not an extraction from Ue/So (F1) | [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean), `[propext]` |
| `mk_extract_sys_closed` | Master system extractor with `h_rows` discharged | **`PROVED (choice-free)`** as an implication; hypothesis equivalent to ¬∃ QuotientSystem (F2) | [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean), `[propext, Quot.sound]` |
| `no_quotient_system_of_mk_extract_sys_closed` | Bridge from integer Farkas conflict to $\neg \exists Q S, \text{QuotientSystem}$ | **`PROVED (choice-free)`** as an implication; hypothesis equivalent to ¬∃ QuotientSystem (F2) | [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean), `[propext, Quot.sound]` |
| `S_factor`, `SG_zero`, `S_cubic` | Factorization $(S-3I)(S+4I) = -G$, $SG = 0$, $S(S-3I)(S+4I) = 0$ | **`PROVED (choice-free)`** | [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean), `[propext, Quot.sound]` |
| `trace_S`, `trace_S_sq`, `count_b`, `count_c` | Spectrum invariants: $\mathrm{Tr}(S)=0, \mathrm{Tr}(S^2)=420, m_3=20, m_{-4}=15, m_0=7$ | **`PROVED (choice-free)`** | [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean), `[propext, Quot.sound]` |
| Route 2 Local Feasibility | Isolated single orbits admit interior slack (deficit = 0.0) | **EXPLORED** (measured by pytest/scripts on sampled skeletons) | [tests/test_adversarial_petersen_kg52.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/tests/test_adversarial_petersen_kg52.py), [scripts/analyze_petersen_kg52_bound.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/scripts/analyze_petersen_kg52_bound.py) |
| Route 1 Spectral Feasibility | Spectrum $0^7, 3^{20}, (-4)^{15}$ is integer and modularly consistent | **EXPLORED** (the spectral facts are PROVED (choice-free) in Z2QuotientSpectrum; their insufficiency is an observation) | [docs/hz2_paths/03_star.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/hz2_paths/03_star.md), [docs/hz2_paths/04_signed.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/hz2_paths/04_signed.md) |
| Step-B coverage over demand vectors alone | Tree over $b \in \{0,1,2\}^{420}$ with $b = 0$ satisfiable (F5) | **Blocked (F5): no tree can verify** | Audit erratum above; `Conway/Z2ExtractSys.lean` (`sysB`) |
| `witness_r00_81_farkas` (chunked) | Kernel certificate for one sampled bucket system (`r00_81`) | **`PROVED (choice-free)`** from the 2026-11-10 olean, one sampled system only; not re-verified 2026-11-11 (`memory_limit`); not linked to any $(Q, S)$ | `Conway/Z2Canonical12Closure.lean`, `[propext, Quot.sound]`; the SIGKILL 137 applies to `scratch/test_pure_nat.lean` only (F6) |
| `partial_stencil_sound` | Soundness of partial stencil refuting $3^{394}$ extensions | **`PENDING`** | Prototype in `scratch/test_claude_coverage.lean` uncertified |
| `coverage_tree_sound` | Soundness of inductive decision tree `CoverageTree` | **`PENDING`** | Dependent on `partial_stencil_sound` |
| `conway_no_quotient_system_of_tree` | Master reduction from certified decision tree to $\neg \exists Q S$ | **`PENDING`** | Architecture specified; formal kernel proof pending |
| `conway_no_quotient_system_of_cert_list` | Master reduction from certified stencil list to $\neg \exists Q S$ | **`PENDING`** | Architecture specified; formal kernel proof pending |
| Concrete Tree Instance (`treeInstance`) | Explicit certified decision tree covering all branches | **`PENDING`** | Search script export in progress |
| Hypothesis $hZ_2$ (`NoInvolutionOneFixed`) | Unconditional non-existence of involution with one fixed point | **`PENDING`** | Open mathematical problem |

---

## 2. Review of Step A and Kernel Performance Optimization

### 2.1 The Step A Result: Isolated Survivor Farkas Certificates

In Step A, empirical searches identified six resilient survivor skeletons (`r00_81`, `r04_145`, `r07_108`, `r07_126`, `r07_198`, `r07_214`). For each witness demand vector $b$, explicit integer dual vectors $y \in \mathbb{Z}^{420}$ were constructed using single-orbit stencils with $-2$ zero-funnel damping:
$$y = \text{embedOrbitStencil}(O^*, \text{mask}).$$
For each isolated survivor, evaluating the boolean predicate
$$\text{verifyFarkasBool}(sys, y) = \text{decide}\left( \sum_{e=0}^{419} \text{pairCapZ}(c_u(e), c_v(e)) < \sum_{i=0}^{419} y_i b_i \right)$$
yields `true`, confirming an integer deficit $LHS - RHS \ge +2 > 0$.

### 2.2 The Kernel Reduction Bottleneck: AST Bloat and Linear Traversals

Initial attempts to certify `verifyFarkasBool` in the Lean 4 kernel via `decide +kernel` failed with out-of-memory errors and kernel timeouts. Forensic analysis identified two structural defects in the term representation:

1. **Linear Traversal Thrashing ($O(N)$ Lists):**  
   Representing the 420 demand entries as a linked list (`List Nat`) accessed via `List.getD r 0` requires $O(r)$ pointer dereferences per query. Across the 420 equations and 420 variable pairs, computing $c_u(e)$, $c_v(e)$, and $y^T b$ requires approximately:
   $$420 \times 420 = 176,400 \text{ matrix evaluations.}$$
   With linked lists of length 420, this generates $\approx 7.4 \times 10^7$ list node steps during kernel normalization, causing severe memory swapping (> 50 GB) and kernel timeouts.

2. **Elaborator AST Bloat (Dependent Proof Terms in Branches):**  
   In early definitions of combinatorial tables (such as `kneserPairs_fast` and `extLinesTable_fast`), each table entry contained dependent subtype terms with embedded proof scripts:
   ```lean
   -- BAD: Embeds proof terms in AST branches
   (⟨0, by decide⟩, ⟨22, by decide⟩)
   ```
   For 420 pairs, this created 840 embedded `by decide` syntax nodes. The Lean 4 elaborator expanded these proof terms into an abstract syntax tree exceeding 12 GB, exhausting memory before kernel reduction could begin.

### 2.3 The Plain Nat Table Refactoring

To achieve deterministic kernel reduction under strict resource bounds (< 300 s, < 2 GiB), the combinatorial tables were refactored into flat, constructive $O(1)$ pattern matching over primitive `Nat`:

```lean
/-- Pure pattern-matching table for the first orbit endpoint of each Kneser pair. -/
def pairO1_nat (e : Nat) : Nat :=
  match e with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0
  | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0
  -- ... 420 plain Nat cases ...
  | _ => 0

/-- Pure pattern-matching table for the second orbit endpoint of each Kneser pair. -/
def pairO2_nat (e : Nat) : Nat :=
  match e with
  | 0 => 22 | 1 => 23 | 2 => 24 | 3 => 25 | 4 => 26
  -- ... 420 plain Nat cases ...
  | _ => 0
```

By eliminating dependent proof terms and linked lists, the Lean 4 compiler generates direct indexed jump tables. In `scratch/test_pure_nat.lean`, kernel reduction for `witness_r00_81_farkas` was prototyped using flat pattern matching. However, empirical testing (`lake env lean scratch/test_pure_nat.lean`) reveals that kernel evaluation of the full 420-term bucket summation still exhausts memory, terminating with SIGKILL (Exit code 137) in that scratch file only. The chunked `witness_r00_81_farkas` in `Conway/Z2Canonical12Closure.lean` is a separate artifact (§1.1 item 1, F6).

---

## 3. Forensic Audit of the Strategic Routes for Step B

Step B requires proving the **Spine Coverage Theorem**: demonstrating that **every** mathematically admissible solution $(Q, S)$ of [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127) generates an infeasible bucket system. We conduct a rigorous forensic audit of the three potential routes outlined in [docs/step_b_spine_coverage_prompt.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/step_b_spine_coverage_prompt.md).

### 3.1 Route 2 Audit: Single-Orbit Local Infeasibility Alone — Observed (EXPLORED)

#### The Hypothesis:
Can an individual orbit $o \in \{0, \dots, 41\}$ be proven infeasible in isolation, without inspecting the demand entries of the other 41 orbits?

#### The Forensic Result:
This hypothesis is **Observed (EXPLORED)** to fail, on sampled skeletons only. As measured in [scripts/analyze_petersen_kg52_bound.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/scripts/analyze_petersen_kg52_bound.py) and checked by the adversarial pytest suite [tests/test_adversarial_petersen_kg52.py](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/tests/test_adversarial_petersen_kg52.py):

1. **Abundant Local Interior Slack:**  
   Each orbit $o$ has 20 incident Kneser pairs, providing 40 binary variables $u_e, v_e \ge 0$. The total bucket demand across the 10 equations of orbit $o$ is strictly constrained by the line incidence equations:
   $$\sum_{k=0}^9 b_k(o) = 12 \quad (\text{clean rows; } 20 \text{ for grid rows, note 65 §2.2, F12}).$$
   The maximum flow capacity of the 20 incident pairs is:
   $$\text{Capacity} = 20 \times 1 = 20 \quad (\text{or } 40 \text{ if } u_e, v_e \text{ flow independently}).$$
   In unconstrained flow (Regime 0), every single-orbit subsystem has interior slack $\ge 28$, yielding deficit $= 0.0000$ (slack figure from `scripts/analyze_petersen_kg52_bound.py`, not re-checked in the 2026-11-11 audit).

2. **Insufficiency of Internal Zero-Funnels (Regime 1):**  
   If we only clamp dead variables caused by internal zero-funnels within orbit $o$ itself ($b_k(o) = 0$), the number of surviving alive variables is always $\ge 24$ (script figure, not re-checked in the 2026-11-11 audit). The surviving capacity satisfies:
   $$\text{Surviving Capacity} \ge 24 \ge 12 = \text{Demand}.$$
   Phase 1 LP optimization confirms:
   $$\min \sum s_i = 0.0000 \quad \text{for all 42 orbits across all witnesses.}$$

3. **Emergent Nature of Infeasibility (Regime 2):**  
   Single-orbit infeasibility is strictly an emergent global phenomenon. In the measured cases, an orbit $o^*$ became infeasible only when cross-orbit zero-funnels ($b_r = 0$) located in neighboring orbits eliminate at least 15 of the 20 incident pairs of $o^*$ (script figure, not re-checked in the 2026-11-11 audit). In the dual certificate, these external zero-funnels require explicit negative multipliers ($Y_z = -2$).  
   **Observed conclusion (EXPLORED):** on the sampled data, no isolated single-orbit contradiction arose, and cross-orbit coupling was needed.

---

### 3.2 Route 1 Audit: Pure Algebraic and Spectral Obstructions on $(Q, S)$ — Observed (EXPLORED)

#### The Hypothesis:
Can the matrix algebra and spectral properties of $(Q, S)$ refute [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127) without branch-and-bound case splitting?

#### The Forensic Result:
This hypothesis is **Observed (EXPLORED)** as insufficient; the spectral facts below are PROVED (choice-free), while their insufficiency is an observation. As analyzed in [docs/hz2_paths/03_star.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/hz2_paths/03_star.md) and [docs/hz2_paths/04_signed.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/docs/hz2_paths/04_signed.md):

1. **Spectral Consistency of the Odd Matrix $S$:**  
   The defining equations of `QuotientSystem` enforce:
   $$S^2 + S = 12 I - G, \quad \text{and} \quad S g_i = 0 \quad (\forall i \in \{0, \dots, 6\}).$$
   In [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean), this is formalized as `S_factor`:
   $$(S - 3I)(S + 4I) = -G.$$
   Since $G = \sum_{i=0}^6 g_i g_i^T$, $S$ annihilates the columns of $G$: $S G = 0$ (`SG_zero`). Multiplying the quadratic equation by $S$ yields:
   $$S^3 + S^2 - 12 S = 0 \implies S(S - 3I)(S + 4I) = 0 \quad (\text{`S_cubic`}).$$
   The minimal polynomial of $S$ restricts its eigenvalues to $\lambda \in \{3, -4, 0\}$.

2. **Uniquely Solvable Integer Multiplicities:**  
   Let $m_3, m_{-4}, m_0$ denote the eigenvalue multiplicities. The system satisfies:
   $$\begin{cases}
   m_3 + m_{-4} + m_0 = 42, \\
   \mathrm{Tr}(S) = 3 m_3 - 4 m_{-4} + 0 m_0 = 0 \implies 3 m_3 = 4 m_{-4}, \\
   \mathrm{Tr}(S^2) = 9 m_3 + 16 m_{-4} = 420.
   \end{cases}$$
   Setting $m_3 = 4k$ and $m_{-4} = 3k$:
   $$9(4k) + 16(3k) = 84k = 420 \implies k = 5.$$
   This yields exact non-negative integer multiplicities:
   $$m_3 = 20, \quad m_{-4} = 15, \quad m_0 = 42 - 20 - 15 = 7.$$
   In [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean), these invariants are verified by `trace_S`, `trace_S_sq`, `count_b`, and `count_c`. Because the nullity of $S$ is exactly 7, matching the dimension of the Fano gauge subspace $\mathrm{span}(g_0, \dots, g_6)$, there is no spectral contradiction.

   **Conclusion:** The continuous and spectral relaxations of $(Q, S)$ show no contradiction on the measured data (EXPLORED). A refutation of [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127) is expected to require the discrete box constraints $S(o, o') \in \{-1, 0, 1\}$, $Q(o, o') \in \{0, 1, 2\}$, and the local matching constraints $u_e + v_e \le 1$.

---

### 3.3 Route 3 Audit: The Certified Spine Coverage Tree (Combinatorial Decomposition Route)

Because the isolated-orbit and spectral checks above did not refute the system, this note retains **Route 3: Certified Decision Tree Coverage** as its architecture. Its status is blocked by F5 (see below).

By recursively partitioning the demand space $\{0, 1, 2\}^{420}$ using partial Farkas stencils, we construct an inductive tree where every terminal leaf is either:
1. An integer Farkas contradiction verified by `verifyPartialStencilBool`.
2. A direct arithmetic contradiction ($b_r = v_1 \land b_r = v_2$ with $v_1 \neq v_2$).
3. A bound violation ($b_r \ge 3$).

This decomposes the global refutation into a finite, kernel-checkable decision tree.

**Status (2026-11-11):** blocked by F5. The decoupling lemma of §4 is correct as algebra, but the tree it feeds cannot verify.

---

## 4. The Partial Stencil Decoupling Theorem

### 4.1 Combinatorial Decoupling of the $3^{420}$ State Space

A complete demand vector $b \in \{0, 1, 2\}^{420}$ spans $3^{420} \approx 10^{200}$ configurations. An inductive tree branching on all 420 entries would exceed $3^{420}$ leaves.

The partial stencil decoupling formulation exploits the sparse support of the integer Farkas certificate $y \in \mathbb{Z}^{420}$:
1. **Target Orbit Support ($10$ entries):** $y$ assigns non-zero signs ($\pm 1$) only to the 10 bucket equations of a chosen orbit $O \in \{0, \dots, 41\}$.
2. **Zero-Funnel Support ($\le 16$ entries):** $y$ assigns weight $-2$ only to a small, explicit list of external row equations $\mathcal{Z} \subset \{0, \dots, 419\}$ that are known to vanish ($b_r = 0$).
3. **Neutral Support ($\ge 394$ entries):** All remaining $420 - 10 - |\mathcal{Z}| \ge 394$ rows receive weight $y_r = 0$.

Because $y_r = 0$ on all neutral rows, their actual demand values $b_r \in \{0, 1, 2\}$ contribute **exactly zero** to both the left-hand demand $y^T b$ and the right-hand pair capacities:
$$y_r \cdot b_r = 0 \cdot b_r = 0.$$
Consequently, if a partial stencil achieves a Farkas conflict for fixed values on $10 + |\mathcal{Z}|$ rows, it refutes **all $3^{394}$ extensions** of $b$ simultaneously.

**Erratum (F5):** this decoupling is correct as algebra, but the tree it feeds is blocked: the branch $b = 0$ of any such tree is satisfiable, so no stencil on that branch can close it.

---

### 4.2 Definition of `partialOrbitStencil` and `partialStencilLHS`

In `scratch/test_claude_coverage.lean`, the partial stencil is formalized constructively:

```lean
/-- Constructs a sparse dual multiplier vector from:
    - O: target orbit in 0..41
    - mask: 10-bit sign mask in 0..1023
    - zeroList: explicit list of row indices r < 420 known to have b r = 0 -/
def partialOrbitStencil (O mask : Nat) (zeroList : List Nat) : Nat → Int :=
  fun r =>
    if r ∈ zeroList then -2
    else if 10 * O ≤ r && r < 10 * O + 10 then
      maskSign10 mask (r - 10 * O)
    else 0

/-- Evaluates totalDualDemandZ using only the 10 local entries b_O of orbit O,
    under the assumption that all rows in zeroList have b r = 0. -/
def partialStencilLHS (O mask : Nat) (zeroList : List Nat) (b_O : Nat → Nat) : Int :=
  sumRangeI 10 (fun k =>
    let r := 10 * O + k
    if r ∈ zeroList then 0
    else maskSign10 mask k * (b_O k : Int))

/-- Checks whether partialOrbitStencil triggers a Farkas conflict for ANY demand vector b
    that agrees with b_O on orbit O and vanishes on zeroList. -/
def verifyPartialStencilBool
    (Au Av : Nat → Nat → Nat) (O mask : Nat) (zeroList : List Nat) (b_O : Nat → Nat) : Bool :=
  let y := partialOrbitStencil O mask zeroList
  let sysDummy : BucketSystem420 := { Au := Au, Av := Av, b := fun _ => 0 }
  decide (sumRangeI 420 (fun e => pairCapZ (dualCuZ sysDummy y e) (dualCvZ sysDummy y e)) <
          partialStencilLHS O mask zeroList b_O)
```

Notice that `verifyPartialStencilBool` evaluates dual pair capacities using `sysDummy` where $b = 0$. Because dual capacities depend only on the matrix columns $A_u, A_v$ and the dual multipliers $y$, they are completely independent of the unassigned demand entries.

---

### 4.3 Proof and Verification of `partial_stencil_sound`

The core decoupling lemma proves that the partial LHS lower-bounds the global demand:

```lean
theorem partial_stencil_demand_eq
    (sys : BucketSystem420) (O mask : Nat)
    (zeroList : List Nat) (b_O : Nat → Nat)
    (hZero : ∀ r ∈ zeroList, sys.b r = 0)
    (hLocal : ∀ k < 10, sys.b (10 * O + k) = b_O k) :
    partialStencilLHS O mask zeroList b_O ≤
      totalDualDemandZ sys (partialOrbitStencil O mask zeroList)
```

From this, the master decoupling theorem is derived:

```lean
theorem partial_stencil_sound
    (sys : BucketSystem420) (O mask : Nat)
    (zeroList : List Nat) (b_O : Nat → Nat)
    (hZero : ∀ r ∈ zeroList, sys.b r = 0)
    (hLocal : ∀ k < 10, sys.b (10 * O + k) = b_O k)
    (hVer : verifyPartialStencilBool sys.Au sys.Av O mask zeroList b_O = true) :
    verifyFarkasBool sys (partialOrbitStencil O mask zeroList) = true
```

**Proof Method:** The proof decomposes the 420-term summation into the 10 entries of orbit $O$, the entries in `zeroList`, and the neutral entries. Each neutral entry contributes $0 \cdot b_r = 0$. Each zero entry contributes $(-2) \cdot 0 = 0$. The capacity sum matches the dummy evaluation identically by `rfl`. Hence, `omega` closes the inequality.  
**Epistemological State:** **`PENDING`**. The algebraic argument is mathematically sound. However, the formal proof script in `scratch/test_claude_coverage.lean` currently contains unresolved goals; in `scratch/temp_test.lean` it is declared as an `axiom`. Formal kernel verification remains pending.

---

## 5. The Inductive Decision Tree (`CoverageTree`)

### 5.1 Syntax of `CoverageTree`

To formalize the branch-and-bound case split in the Lean 4 kernel, we define the inductive datatype `CoverageTree`:

```lean
inductive CoverageTree where
  | leaf_farkas (O : Nat) (mask : Nat) (zeroList : List Nat) (b_O : List Nat)
  | leaf_contradiction (r : Nat) (v1 v2 : Nat)
  | leaf_bound_violation (r : Nat)
  | split_012 (r : Nat) (t0 t1 t2 : CoverageTree)
  deriving Repr, DecidableEq
```

- `leaf_farkas`: Terminal leaf refuted by `partialOrbitStencil O mask zeroList` against local demand `b_O`.
- `leaf_contradiction`: Terminal leaf where the branch context asserts conflicting values $b_r = v_1$ and $b_r = v_2$ with $v_1 \neq v_2$.
- `leaf_bound_violation`: Terminal leaf asserting $b_r \ge 3$, violating the global invariant $b_r \le 2$. Note: `verifyTreeBool` returns `false` on this leaf (§5.2), so this leaf type can never close a branch.
- `split_012`: Internal decision node branching on the three ternary values $b_r \in \{0, 1, 2\}$.

---

### 5.2 Branch Context and Boolean Decider `verifyTreeBool`

A branch path is defined by a context $\Gamma = \text{List } (\text{Nat} \times \text{Nat})$ recording the branch assignments $(r, v)$ where $b_r = v$.

The executable validator `verifyTreeBool` checks whether a tree is structurally valid and soundly refutes all branches:

```lean
abbrev BranchCtx := List (Nat × Nat)

def ctxHas (ctx : BranchCtx) (r v : Nat) : Bool :=
  ctx.any (fun p => p.1 == r && p.2 == v)

def verifyTreeBool (Au Av : Nat → Nat → Nat) (ctx : BranchCtx) (tree : CoverageTree) : Bool :=
  match tree with
  | .leaf_farkas O mask zeroList b_O =>
    (O < 42) &&
    (b_O.length == 10) &&
    zeroList.all (fun r => ctxHas ctx r 0) &&
    (List.range 10).all (fun k => ctxHas ctx (10 * O + k) (b_O.getD k 0)) &&
    verifyPartialStencilBool Au Av O mask zeroList (fun k => b_O.getD k 0)
  | .leaf_contradiction r v1 v2 =>
    (v1 != v2) && ctxHas ctx r v1 && ctxHas ctx r v2
  | .leaf_bound_violation _ =>
    false
  | .split_012 r t0 t1 t2 =>
    (r < 420) &&
    verifyTreeBool Au Av ((r, 0) :: ctx) t0 &&
    verifyTreeBool Au Av ((r, 1) :: ctx) t1 &&
    verifyTreeBool Au Av ((r, 2) :: ctx) t2
```

---

### 5.3 Soundness Theorem `coverage_tree_sound`

The soundness theorem proves that if `verifyTreeBool` returns `true` on an empty context, the bucket system is unconditionally unsatisfiable:

```lean
def CtxHolds (sys : BucketSystem420) (ctx : BranchCtx) : Prop :=
  ∀ p ∈ ctx, sys.b p.1 = p.2

theorem coverage_tree_sound
    (sys : BucketSystem420) (tree : CoverageTree) (ctx : BranchCtx)
    (hB : ∀ r < 420, sys.b r ≤ 2)
    (hCtx : CtxHolds sys ctx)
    (hVer : verifyTreeBool sys.Au sys.Av ctx tree = true) :
    ¬ ∃ u v : Nat → Nat, SatisfiesBucketSystem sys u v
```

**Proof Method:** Structural induction on `tree`:
1. For `leaf_farkas`, `ctxHas_sound` proves that $b$ vanishes on `zeroList` and matches `b_O` on orbit $O$. Applying `partial_stencil_sound` produces a global Farkas conflict, contradicting satisfiability via `global_farkas_integer_conflict`.
2. For `leaf_contradiction`, $b_r = v_1$ and $b_r = v_2$ with $v_1 \neq v_2$ directly yields a contradiction via `omega`.
3. For `split_012`, since $b_r \le 2$ by `hB`, we have $b_r \in \{0, 1, 2\}$. The induction hypotheses `ih0`, `ih1`, and `ih2` refute all three subcases.  
**Epistemological State:** **`PENDING`**. The structural induction is mathematically rigorous, but transitively depends on `partial_stencil_sound`, which is pending formal kernel certification.

---

### 5.4 Master Reduction Theorems

Connecting `coverage_tree_sound` to [`QuotientSystem Q S`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean#L103-L127) yields the master architectural theorems:

```lean
/-- Master Tree Reduction: A certified decision tree refutes QuotientSystem. -/
theorem conway_no_quotient_system_of_tree
    {QuotientSystem : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → Prop}
    (sysAu sysAv : Nat → Nat → Nat)
    (sysB_spine : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Nat))
    (h_bridge : ∀ Q S, QuotientSystem Q S →
      (∀ r < 420, sysB_spine Q S r ≤ 2) ∧
      ∃ u v : Nat → Nat, SatisfiesBucketSystem { Au := sysAu, Av := sysAv, b := sysB_spine Q S } u v)
    (tree : CoverageTree)
    (h_cert : verifyTreeBool sysAu sysAv [] tree = true) :
    ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S

/-- Master Certificate List Reduction: A finite list of partial stencils refutes QuotientSystem. -/
theorem conway_no_quotient_system_of_cert_list
    {QuotientSystem : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → Prop}
    (sysAu sysAv : Nat → Nat → Nat)
    (sysB_spine : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Nat))
    (h_bridge : ∀ Q S, QuotientSystem Q S →
      ∃ u v : Nat → Nat, SatisfiesBucketSystem { Au := sysAu, Av := sysAv, b := sysB_spine Q S } u v)
    (certs : List StencilCert)
    (h_verified : verifyCertListBool sysAu sysAv certs = true)
    (h_coverage : ∀ Q S, QuotientSystem Q S → ∃ c ∈ certs, MatchesStencilCert (sysB_spine Q S) c) :
    ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S
```

Both reduction theorems specify the formal reduction architecture. Because their soundness relies on `partial_stencil_sound`, their kernel certification remains **`PENDING`**.

---

## 6. Current Status, Reproduction Commands, and Exact Remaining Work

### 6.1 Current Status: Reduction Architecture vs Pending Tree Instance

In accordance with Section 1 and Section 3 of [AGENTS.md](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/AGENTS.md):
- **What is PROVED:**  
  The mathematical duality theory and integer Farkas conflict theorems in [Conway/Z2K5Propagator.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2K5Propagator.lean), the matrix extraction bridges in [Conway/Z2ExtractSys.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2ExtractSys.lean), and the spectral equations and invariants in [Conway/Z2QuotientSpectrum.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2QuotientSpectrum.lean) are **`PROVED (choice-free)`**, depending strictly on standard foundations `[propext, Quot.sound]`. The extraction bridges are implications only: `h_rows` is definitional (F1), and the Farkas hypotheses are equivalent to $\neg \exists\, Q\, S$ (F2). A non-tautological extraction is **`PENDING`** (F4).
- **What is EXPLORED:**  
  The two-round $K_5$ bound propagator, the corpus audit of 1,741 skeletons, and the adversarial Petersen test suites are **`EXPLORED`** (F13) and pass their pytest unit tests. The decision tree and pattern matching prototypes in `scratch/` are **`EXPLORED`**.
- **What is PENDING:**  
  The partial stencil soundness theorem (`partial_stencil_sound`), the tree soundness theorem (`coverage_tree_sound`), the witness kernel reduction, the concrete certified decision tree instance (`treeInstance`), the coverage premise `h_coverage`, and the underlying mathematical hypothesis $hZ_2$ remain strictly **`PENDING`**. It is strictly forbidden to claim that $hZ_2$ is unconditionally resolved.

---

### 6.2 Reproduction Commands and Kernel Verification

To verify the deliverables and audit results documented in this note:

#### 1. Lean 4 Kernel Axiom Audit:
```bash
# Verify the mathematical bridges and duality theorems
lake build Conway.Z2K5Propagator Conway.Z2ExtractSys Conway.Z2Canonical12Closure

# Inspect axioms for choice-free compliance
lake env lean Conway/Z2ExtractSys.lean
```
*Expected Output:* Exit code 0. `#print axioms` displays only `[propext, Quot.sound]`.

#### 2. Adversarial Petersen Combinatorial Suite:
```bash
# Verify the impossibility of purely local single-orbit refutations
python3 -m pytest tests/test_adversarial_petersen_kg52.py -v
```
*Expected Output:* 12 passed tests verifying girth 5, maximum independent sets $\alpha = 4$, and $deficit = 0.0000$ in isolated regimes.

#### 3. Bound Propagator Test Suite:
```bash
# Verify the two-round K5 propagator and exact integer duals
python3 -m pytest tests/test_k5_bound_propagator.py -v
```
*Expected Output:* 4 passed tests verifying column-sum $\le 2$ bounds and integer gap $LHS - RHS = +2 > 0$.

---

### 6.3 Concrete Engineering Roadmap to Spine Coverage

To close the remaining **`PENDING`** gap and achieve the unconditional resolution of $hZ_2$, the following concrete engineering tasks are established:

1. **Blocked: F5.** Before any tree synthesis, prove constraints on $b$ from `QuotientSystem` (a non-tautological `h_rows`, F4). Items 3-6 stay blocked until this is done.
2. **Formalization of `partial_stencil_sound` in Pure Lean 4:**  
   Complete the interval decomposition lemma for `sumRangeI` to certify `partial_stencil_sound` and `coverage_tree_sound` with 0 `sorry`, 0 `sorryAx`, and choice-free axioms `[propext, Quot.sound]`.

3. **Blocked until item 1: Automated Tree Synthesis via Branch-and-Bound:**  
   Execute a specialized Python search script that performs branch-and-bound over the 420 demand variables, selecting branching variables with maximum zero-funnel cascading potential. For each leaf, the script queries the partial stencil solver to find a 10-bit mask and minimal `zeroList` satisfying `verifyPartialStencilBool`.

4. **Blocked until item 1: Modular Chunking of the Tree Declaration:**  
   To prevent elaborator memory exhaustion on large decision trees, the synthesized tree must be emitted into modular Lean chunks (e.g. subtrees of depth $\le 5$ defined as separate lemmas), assembled hierarchically in the final module.

5. **Blocked until item 1: Kernel Verification of the Concrete Tree:**  
   Execute `lake env lean Conway/Z2SpineCoverage.lean` to verify `verifyTreeBool sysAu sysAv [] treeInstance = true` via `decide +kernel`.

6. **Blocked until item 1: Master Derivation:**  
   Combine the verified tree with `conway_no_quotient_system_of_tree` and `noInvolution_of_noQuotient` in [Conway/Z2Quotient.lean](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean) to formally establish `NoInvolutionOneFixed` ($hZ_2$) in the Lean 4 kernel.
