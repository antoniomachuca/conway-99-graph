# hZ2: Prompts and Specifications for the Five Strategic Routes

Date: 2026-10-26. Status of hZ2: **PENDING**.

---

## Executive Context and Situation Assessment

Conway's 99-graph problem remains open. In the conditional classification of automorphisms ([`GrandClassificationDisc.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/ConwayLattice/GrandClassificationDisc.lean)), rigidity is formally reduced to two hypotheses:
$$\mathrm{Aut}(G) = \{1\} \impliedby \mathbf{hZ2} \wedge \mathbf{hP11}$$

*   $\mathbf{hLit}$ is **PROVED (choice-free)**.
*   $\mathbb{Z}_3$ (fpf and fixed-3) is **PROVED (classical)** via the Eisenstein lattice discriminant obstruction ([`Bridge.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/ConwayLattice/Bridge.lean), [`Fixed3Bridge.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/ConwayLattice/Fixed3Bridge.lean)).
*   $\mathbf{hP11}$ is **PROVED at CNF scope** (CaDiCaL 1.9.5 and Kissat 4.0.4 both `s UNSATISFIABLE`, verified with `drat-trim` `s VERIFIED` on disk).
*   **$\mathbf{hZ2}$ (no involution with exactly one fixed point) is the SOLE remaining open mathematical hypothesis.**

### Current State of hZ2 on Disk
1.  **Structural Kernel Reductions (PROVED (choice-free), axioms `[propext, Quot.sound]`):**
    *   Existence of an involution with 1 fixed point is equivalent to the existence of a `flip84`-invariant Conway residual $X$ on 84 vertices ([`Z84Subconstituent.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z84Subconstituent.lean)).
    *   `noTwin`: No residual is completely twin ([`Z2NoTwin.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2NoTwin.lean)).
    *   `noTwoTwin`: No residual has two quotient-twin edges ([`Z2TwoTwin.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2TwoTwin.lean)).
    *   Teorema P (`noTwinEdge`): No edge has all six edge-pairs of kind 2 ([`Z2NoTwinEdge.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2NoTwinEdge.lean)).
    *   Teorema P′ (`noKDeg3`): No edge has 3 kind-2 edge-pairs. That is, the kind-2 graph $K$ on 7 matching edges has maximum degree $\Delta(K) \le 2$ ([`Z2Q0Deg3.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Q0Deg3.lean)).
    *   Reduction `noInvolution_iff_kdeg2`: $hZ2$ holds iff no residual has $\Delta(K) \le 2$. There are **29 isomorphism types** of graphs $K$ on 7 vertices with $\Delta(K) \le 2$.
2.  **Quotient Formulation vs Residual Formulation:**
    *   *Residual CNF (`cnfZ2bc`, 963k vars):* Has Lean soundness bridges, but 12-hour and 6-hour runs of all 12 cut subcases timed out on omarchy (`rc=124`, 45M conflicts). The full residual is too large for plain CDCL.
    *   *Even-Quotient CNF (`kc_*.cnf`, ~168k vars):* Models the 42-orbit quotient ([`Z2Quotient.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean), [`scripts/z2_quotient_cnf.py`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/scripts/z2_quotient_cnf.py)).
        *   Of the 1,010 quotient cubes, Teorema P′ removes all with $\Delta(K) \ge 3$.
        *   **12 open cubes remain:** 0 ($K = \emptyset$), 278, 897, 899, 951, 985, 989, 1002, 1004, 1007, 1008, 1009.
        *   Cube 989 ($K = P_5$) was refuted on omarchy on 2026-10-25 by CaDiCaL in 13h 50m and certified by `drat-trim` `s VERIFIED` (`PROVED at CNF scope`).
        *   **CRITICAL GAP:** The quotient encoder is a Python script without a Lean soundness bridge. To discharge $hZ2$, the quotient CNF must be exported and proved sound in Lean!
3.  **Auditoría de omarchy (2026-10-26 12:53):**
    *   `kc_0000_redo.cnf` (Cube 0, $K = \emptyset$) carries ParaFROST on GPU (PID 2700) running for **49 hours**. It has produced a **105 GB DRAT file** (`kc_0000.drat`) with only 120 GB of disk remaining. It is a Python encoding without a Lean bridge.
    *   `z2_cut10_20261026/`: The 10 residual cut CNFs all hit the 6h timeout (`rc=124`).

---

## The Five Strategic Routes to Close hZ2

Below are five self-contained, non-colliding prompts. Each prompt defines an autonomous angle of attack designed to be handed to a dedicated agent session.

```
Route 1: Formal Lean Bridge for the 42-Orbit Quotient CNF (Engineering / Lean Kernel)
Route 2: Algebraic and Spectral Obstruction of K = ∅ (Pure Mathematics / Lean Proof)
Route 3: Exclusion of Vertices of K-Degree 2 via 3-Anchor Coupling (Structural Math / MILP)
Route 4: Certified DRAT Refutation of the 11 Open Cubes with Edges (K ≠ ∅) on Omarchy (SAT Engineering)
Route 5: Symmetry-Breaking Star-Orbit Decomposition for K = ∅ (Cube 0) (Cube-and-Conquer SAT)
```

---

## Route 1: Formal Lean Bridge for the 42-Orbit Quotient CNF

### Objective
Create a Lean 4 module that exports the 42-orbit quotient CNF from [`Conway/Z2Quotient.lean`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/Conway/Z2Quotient.lean) (`QuotientSystem Q S`) and proves its kernel soundness bridge:
$$\text{FlipConway } X \implies \text{Satisfiable } (\text{cnfQuotient})$$
This allows every verified DRAT refutation of the quotient cubes (such as Cube 989 and the remaining 11 cubes) to formally count toward $hZ2$ under `AGENTS.md`.

```text
You are working on Route 1 of the hZ2 closure plan for Conway's 99-graph.
Target: Formalize the CNF encoding of `Z2Quotient.QuotientSystem` in Lean 4 with a proved soundness bridge, mirroring the Python encoder scripts/z2_quotient_cnf.py.

CONTEXT & MOTIVATION
- `Conway/Z2Quotient.lean` defines `QuotientSystem Q S` and proves `quotient_forward` and `noInvolution_of_noQuotient` (PROVED choice-free, axioms [propext, Quot.sound]).
- The Python encoder `scripts/z2_quotient_cnf.py` produces formulas of ~168k variables (even quotient) and ~328k variables (full quotient), which solve exponentially faster than the 963k-variable residual CNFs. Cube 989 was solved in 13.8h.
- However, because `scripts/z2_quotient_cnf.py` has no Lean bridge, its refutations are classified as EXPLORED / PROVED at CNF scope, but do not discharge hZ2.
- Building the Lean-certified exporter bridges this gap permanently.

TASKS
1. Inspect `Conway/Z2Quotient.lean`, `Conway/Z2CNF.lean` and `scripts/z2_quotient_cnf.py`.
2. Define `Conway/Z2CnfQuotient.lean`:
   - Enumerate variables for P(o, w) (indicator for Q(o, w) = 2) and B(o, w) (indicator for Q(o, w) = 1) for unordered pairs 0 ≤ o < w < 42 (861 pairs).
   - Encode the clauses:
     * exactly one P per row (42 rows)
     * at most one of P and B per pair (861 pairs)
     * row sum of Q = 2P + B equals 12
     * (Ue): edge projections over the 7 matching edges
     * (U): off-diagonal common neighbor counts (using unary or sorting networks as in Z2CNF)
   - Prove `cnfQuotient_sound`: For any Q and S satisfying `QuotientSystem Q S`, the clause set is satisfiable.
3. Write `Z2CnfQuotientTxt.lean` and register `[[lean_exe]]` `name = "z2cnfquotient"` in `lakefile.toml`.
4. Ensure the exported DIMACS file matches the clause structure of `scripts/z2_quotient_cnf.py`.
5. Prove the bridge theorem:
   `theorem noInvolution_of_quotient_cubes (hunsat : ...) : NoInvolutionOneFixed`

RULES
- Standard foundations only: axioms ⊆ [propext, Quot.sound]. 0 sorry.
- Lean 4.33.1. Build targets individually (`lake build Conway.Z2CnfQuotient`). Physical footprint under 2 GiB.
- Output documentation in `docs/hz2_paths/17_quotient_bridge.md`.
```

---

## Route 2: Algebraic and Spectral Obstruction of $K = \emptyset$

### Objective
Exclude the generic case $K = \emptyset$ (no kind-2 edge-pairs, i.e., $Q(o, \text{mate } o) \le 1$ for all 21 pairs) by finding an algebraic or spectral contradiction inside `QuotientSystem Q S`.

```text
You are working on Route 2 of the hZ2 closure plan for Conway's 99-graph.
Target: Find a closed-form algebraic, modular, or spectral contradiction showing that no `QuotientSystem Q S` can have K = ∅.

CONTEXT & KNOWN ALGEBRA (Conway/Z2Quotient*.lean, PROVED choice-free)
- `Z2QuotientSpectrum.lean`: tr(S) = 0, tr(S²) = 420.
- `(S - 3I)(S + 4I) = -G` where G is the Gram matrix of edge-signed vectors g_i.
- `S * g_i = 0` for all 7 vectors g_i. Thus, the 7 vectors g_i span an isotropic / null subspace of S, and S acts on the 35-dimensional orthogonal complement.
- `Z2QuotientMod7.lean`: S² + S ≡ 0 (mod 7).
- `Z2QuotientMate.lean`: Every orbit has a unique partner orbit. When K = ∅, every partner is disjoint from the base edge, so Q(o, mate o) ≤ 1 for all 42 orbits.
- In particular, S(o, mate o) ∈ {-1, 0, 1}.

TASK
1. Formulate the matrix relations of (Q, S) when K = ∅.
2. In K = ∅, the 42 orbits split into 21 mate pairs, and no pair has Q = 2.
   Examine the quadratic forms and trace identities:
   - What does Σ_o S(o, mate o) evaluate to under the spectral decomposition?
   - Does the Gram matrix of the mate pairing commute or anti-commute with S?
   - Check the eigenvalues of S restricted to the complement of {g_i}. S has minimal polynomial dividing (x - 3)(x + 4) on that subspace, so eigenvalues are in {3, -4}.
   - Tr(S) = 3 * d₁ - 4 * d₂ = 0 with d₁ + d₂ = 35. This gives 7 * d₁ = 140 ⇒ d₁ = 20, d₂ = 15!
   - Tr(S²) = 9(20) + 16(15) = 180 + 240 = 420. This is an exact integer match!
3. Now investigate the pairing operator M (the permutation matrix swapping mate orbits):
   - What is Tr(S * M)? Note that (S * M)[o, o] = S(o, mate o).
   - In K = ∅, S(o, mate o) can only be ±1 (when Q=1) or 0 (when Q=0).
   - Check whether Tr(S * M) is constrained by M * g_i = -g_i or similar symmetry.
4. Screen candidate identities against the 363 non-twin control involutions (`scripts/z2_nontwin_controls.py`).
5. If an algebraic contradiction emerges, formalize in `Conway/Z2KEmptyAlgebraic.lean`.

RULES
- Rigorous mathematical auditor tone. No wishful thinking.
- Document progress and obstacles in `docs/hz2_paths/20_kempty_algebraic.md`.
```

---

## Route 3: Exclusion of Vertices of $K$-Degree 2 via 3-Anchor Coupling

### Objective
Exclude any residual where some matching edge has exactly two kind-2 edge-pairs ($K$-degree 2). If successful, this mathematical reduction eliminates 25 of the 29 types of $K$, leaving only the 4 matchings ($K = \emptyset, P_2, 2P_2, 3P_2$).

```text
You are working on Route 3 of the hZ2 closure plan for Conway's 99-graph.
Target: Find a k = 14 parity or MILP obstruction for an edge of K-degree 2, bypassing the limitation of note 16.

LESSON FROM NOTE 16 (docs/hz2_paths/16_q0_kdeg2.md)
- Note 16 tested two anchors (0 and 2) with the far-far adjacency A_W on the 24 vertices avoiding edges 0, 1, 2.
- The system was consistent modulo 2 (rank 529, no 0=1) and the LP relaxation was feasible (residual 2.7e-13).
- Reason: S1 only supplies 2 saturated edge-pairs. Theorem P' needed 3 saturated edge-pairs to produce an exact odd-versus-even contradiction. Two anchors leave enough degrees of freedom for fractional and parity consistency.

THE NEW APPROACH: THREE ANCHORS OR QUOTIENT-LEVEL S-SIGNS
1. Anchor edge 0 with kind-2 pairs {0,1} and {0,2}.
2. Add Anchor 4 on edge 2. Anchor 4 was explicitly omitted in note 16 (§2, §6).
   - Adding anchor 4 determines the odd points of edge 2 directly without relying on flip-invariance projections.
   - It closes the triangle of anchors 0, 2, 4 over the kind-2 pairs {0,1} and {0,2}.
3. Couple the sign matrix S from the 42-orbit quotient:
   - For every kind-2 pair, S1 fixes primary edges.
   - Include the cycle condition: on any triangle of kind-2 edges, or on the 4-cycle of far vertices, the product of signs in S is constrained by (S).
4. Run GF(2) elimination and HiGHS MILP as a child of `scripts/z2_q0_parity/run_child.py`.
5. Positive control: NSAT = 3 must fail with rank 121 (Theorem P').
6. If a contradiction appears:
   - Extract the minimal unsat core of rows.
   - Check whether it holds across all star classes.
   - Formalize in `Conway/Z2Q0KDeg2.lean` (axioms [propext, Quot.sound]).

RULES
- Report screening counts on the 363 controls.
- Output in `docs/hz2_paths/19_kdeg2_three_anchors.md`.
```

---

## Route 4: Certified Refutation of the 11 Open Cubes with Edges ($K \ne \emptyset$) on Omarchy

### Objective
Systematically refute and verify via `drat-trim` the 11 open cubes that contain at least one kind-2 edge ($K \ne \emptyset$) in the 42-orbit quotient.

```text
You are working on Route 4 of the hZ2 closure plan for Conway's 99-graph.
Target: Execute and certify refutations for the 11 open kind-2 cubes with |K| ≥ 1 on omarchy.

THE 11 OPEN CUBES (from 10_open_cubes.txt and Theorem P'):
- Cube 1009: |K| = 1, maxdeg 1 (P₂)
- Cube 1002: |K| = 2, maxdeg 1 (2 P₂)
- Cube 897:  |K| = 3, maxdeg 1 (3 P₂)
- Cube 1008: |K| = 2, maxdeg 2 (P₃)
- Cube 985:  |K| = 3, maxdeg 2 (P₃ + P₂)
- Cube 1004: |K| = 3, maxdeg 2 (P₄)
- Cube 1007: |K| = 3, maxdeg 2 (C₃)
- Cube 899:  |K| = 4, maxdeg 2 (P₄ + P₂)
- Cube 951:  |K| = 4, maxdeg 2 (2 P₃)
- Cube 278:  |K| = 4, maxdeg 2 (P₃ + 2 P₂)
(Note: Cube 989 (|K|=4, P₅) was already refuted on 2026-10-25 with drat-trim s VERIFIED).

WHY THESE CUBES ARE TRACTABLE
- Each has |K| ≥ 1, meaning at least one pair is saturated (kind 2). S1 imposes exact mass constraints, cutting the search space drastically compared to Cube 0.
- Cube 989 solved in 13.8h. Cubes 76, 541, 936 solved in minutes to hours.

PROCEDURE ON OMARCHY (100.124.116.26)
1. Ensure no rogue processes are running. Check disk space (`df -h`). Never start a job if disk free is < 40 GB.
2. In `~/conway_kit/z2_kcubes_20261026/`, prepare the CNF files using the verified Python quotient generator or the Lean exporter from Route 1.
3. Compute and log sha256 for all 11 files in `provenance.txt`.
4. Run CaDiCaL 2.1.3 with binary DRAT output, timeout cap 18h per cube, `nice 10`.
5. For each `s UNSATISFIABLE`, run `drat-trim -t` immediately. Verify `s VERIFIED`.
6. Compress the DRAT proof with `zstd -19` and log SHA256 and byte sizes.

RULES
- Only `s VERIFIED` by drat-trim counts as PROVED at CNF scope.
- Log status and conflicts in `docs/hz2_paths/21_open_cubes_log.md`.
```

---

## Route 5: Symmetry-Breaking Star-Orbit Decomposition for $K = \emptyset$ (Cube 0)

### Objective
Break the monolithic search for Cube 0 ($K = \emptyset$) by partitioning its 645,120-element symmetry group $\mathrm{Aut}(K = \emptyset) = 2^7 \rtimes S_7$ into canonical star-orbit subcubes, avoiding massive 100+ GB proof bloat.

```text
You are working on Route 5 of the hZ2 closure plan for Conway's 99-graph.
Target: Partition the hardest case K = ∅ into a tree of small, highly constrained subcubes that solve rapidly without memory or disk exhaustion.

PROBLEM WITH THE MONOLITHIC RUN
- ParaFROST on kc_0000_redo.cnf has run for 49 hours and generated a 105 GB DRAT file without a verdict. A single 100+ GB proof risks disk overflow and cannot be checked cleanly by drat-trim.

THE DECOMPOSITION STRATEGY
1. In K = ∅, every matching edge carries only kind-0 or kind-1 pairs.
2. Fix edge 0. The relabelling stabilizer of edge 0 in 2⁷ ⋊ S7 has order:
   2⁶ × 6! = 64 × 720 = 46,080.
3. The local star configuration at edge 0 is defined by the involution data (μ₀, ν̃₀) on the 12 points avoiding edge 0.
   - Under the 46,080 symmetries, the pair (μ₀, ν̃₀) splits into ~2,345 canonical symmetry classes.
   - Further restricting to K = ∅ (no common twin pair) reduces this count significantly.
4. Each class fixes additional units on the quotient/residual variables.
5. Create a generator `scripts/z2_kempty_stars/export_kempty_cubes.py`:
   - Enumerate the non-isomorphic star classes.
   - Export each as a cube (a set of unit assumptions) added to the base K = ∅ CNF.
6. Benchmark a sample of 20 classes with CaDiCaL (timeout 300 s per cube):
   - Determine whether fixing the star configuration causes instant unit propagation and fast refutation (as occurred in Z3Fixed3 normal forms).
7. If the sample refutes in seconds, schedule the full batch across the worker cores.

RULES
- Triage first without DRAT.
- Document class counts and benchmark results in `docs/hz2_paths/22_kempty_star_split.md`.
```

---

## Summary of Allocation and Dependency Flow

```mermaid
flowchart TD
    subgraph Theoretical_Branch["Theoretical Branch (Lean & Math)"]
        R2["Route 2: Algebraic/Spectral Obstruction (K = ∅)"]
        R3["Route 3: 3-Anchor Elimination of K-degree 2"]
    end

    subgraph Certification_Branch["Certification & Solving Branch"]
        R1["Route 1: Formal Lean Bridge for Quotient CNF"]
        R4["Route 4: omarchy DRAT on 11 Cubes (K ≠ ∅)"]
        R5["Route 5: Star-Orbit Split for K = ∅ (Cube 0)"]
    end

    R1 -->|"Certified bridge to Lean kernel"| R4
    R1 -->|"Certified bridge to Lean kernel"| R5
    R3 -->|"Eliminates 25/29 K-types (leaves 4 matchings)"| R4
    R2 -->|"If proved, eliminates Cube 0 without SAT"| hZ2["hZ2: PROVED"]
    R4 & R5 -->|"All cubes refuted + Lean bridge"| hZ2
```

### Recommendation on Priority
1.  **Immediate Action on Omarchy:** Check and manage PID 2700 (`kc_0000.drat`, 105 GB) to prevent server disk overflow.
2.  **Top Engineering Priority:** **Route 1** (Lean bridge for Quotient CNF). Without it, any SAT refutation of the quotient remains unbridged in the kernel.
3.  **Top Solver Priority:** **Route 4** (the 11 open cubes with $K \ne \emptyset$), where constraints are tight and solving is proven feasible.
4.  **Parallel Exploration:** **Route 2** (algebraic test of $K = \emptyset$) and **Route 5** (star-orbit decomposition of $K = \emptyset$).
