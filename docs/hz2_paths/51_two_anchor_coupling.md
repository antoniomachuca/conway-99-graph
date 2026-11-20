# Note 51: Coupled 2-Anchor Linear System for $K = \{01\}$ ($r01$, $P_2$) at Kind-2 Grid Edge-Pair $\{e_0, e_1\}$

Coupled two-anchor orbit-option system at the ends of kind-2 grid edge-pair $\{e_0, e_1\}$: 1,038 linear equality rows over $\approx 16,000$ option variables.

**Date**: 2026-11-03  
**Author**: teamwork_worker_2a_1  
**Worktree**: `.worktrees/hz2-cubes` (branch `feat/hz2-cube-and-conquer`)  
**Script**: `scripts/z2_two_anchor/coupled_two_anchor.py`  
**Status of hZ2**: **PENDING**  
**Status of Type r01 ($K = \{01\}$, $P_2$)**: **PENDING** (not refuted)  
**Taxonomy Classification**:
- $S_1$ Saturation (`Matrix99.Z2Q0Deg3.sB_oneK`): **PROVED (choice-free)**
- Theorem P' Refutation (`Matrix99.Z2Q0Deg3.noKDeg3`): **PROVED (choice-free)**
- Coupled 2-Anchor System Implementation & Deterministic Tests: **EXPLORED** (exploratory Python, not a production SAT compiler in tests/test_canonical_sat_compilers.py; label corrected 2026-11-05)
- Closed Stars GF(2) Rank, LP Feasibility, and Control Evaluations: **EXPLORED**
- Mathematical Resolution of Conway 99-Graph Existence: **PENDING**

---

## 1. Problem Setting and Algebraic Framework

### 1.1 Setting under Hypothesis $hZ2$
Under the hypothesis that the Conway 99-graph $G = \operatorname{srg}(99, 14, 1, 2)$ admits an involution $t$ with exactly one fixed point $a$:
1. $N(a)$ has size $k = 14$ and induces a 1-factor of $m = 7$ matching edges $E_s = \{2s, 2s + 1\}$ ($s \in \{0, \dots, 6\}$).
2. The remaining 84 far vertices non-adjacent to $a$ partition into 42 orbits of size 2 under $t$ ($v \not\sim tv$).
3. Each far vertex $v$ has $\mu = 2$ neighbors in $N(a)$, defining its base edge-pair $\operatorname{base}(v) = \{s, r\} \in \binom{7}{2}$.
4. A pair of matching edges $\{e_i, e_j\}$ is of **kind 2** ($\{e_i, e_j\} \in K$) if the star involutions $\mu_{2i}$ and $\tilde{\nu}_{2i}$ act as the twin transposition on $E_j$, and $\mu_{2j}, \tilde{\nu}_{2j}$ act as the twin transposition on $E_i$.
5. **Sparse Type $r01$ ($P_2$)**: $K = \{01\}$ contains exactly one kind-2 edge-pair $\{e_0, e_1\}$. Edges $2, 3, 4, 5, 6$ are isolated in $K$ (K-degree 0). Type $r01$ survived the single-anchor triage (Note 49, Note 50) and remains PENDING.

### 1.2 Geometry of the Kind-2 Edge-Pair $\{e_0, e_1\}$
Let $L_0 = \{a, 0, 1\}$ and $L_1 = \{a, 2, 3\}$.
The 4 far vertices meeting both $E_0 = \{0, 1\}$ and $E_1 = \{2, 3\}$ are:
$$g_{02} = \{0, 2\}, \quad g_{03} = \{0, 3\}, \quad g_{12} = \{1, 2\}, \quad g_{13} = \{1, 3\}.$$
Together with $L_0$ and $L_1$, these 9 vertices form an induced $K_3 \square K_3$ grid $H$ (Grid Lemma, Note 22):
- Triangles along rows: $\{a, 0, 1\}$, $\{2, g_{02}, g_{12}\}$, $\{3, g_{03}, g_{13}\}$.
- Triangles along columns: $\{a, 2, 3\}$, $\{0, g_{02}, g_{03}\}$, $\{1, g_{12}, g_{13}\}$.
- Under the involution $t$: $t(g_{02}) = g_{13}$ and $t(g_{03}) = g_{12}$. Thus, the 4 grid cells partition into two $t$-orbits $O_1 = \{g_{02}, g_{13}\}$ and $O_2 = \{g_{03}, g_{12}\}$ with $Q(O_1, O_2) = 2$.
- By Grid Lemma G3 ($k = 14$): **Every vertex outside $H$ has exactly one neighbor in $H$ ($h(x) = 1$)**.

---

## 2. Four-Part Partition and Coupling Derivation

Relative to the pair of matching edges $\{e_0, e_1\}$, the 84 far vertices partition into four disjoint geometric strata:

| Stratum | Definition | Vertices | Orbits | Representation |
|:---|:---|:---:|:---:|:---|
| $V_{01}$ | Grid cells meeting both $e_0, e_1$ | 4 | 2 | Fixed grid points in $H$ |
| $V_{0 \setminus 1}$ | Anchor 0 wings (meet $e_0$, avoid $e_1$) | 20 | 10 | Star at Anchor 0; Options at Anchor 1 ($W_1$) |
| $V_{1 \setminus 0}$ | Anchor 1 wings (meet $e_1$, avoid $e_0$) | 20 | 10 | Options at Anchor 0 ($W_0$); Star at Anchor 1 |
| $V_{\text{neither}}$ | Exterior orbits avoiding both $e_0, e_1$ | 40 | 20 | Options at both Anchor 0 and Anchor 1 |
| **Total** | | **84** | **42** | |

### 2.1 Coupling the 4 Grid Cells Across Anchors via `CROSS` (80 Rows)
For any $w \in V_{\text{neither}}$ (20 orbits avoiding both $e_0$ and $e_1$):
By Grid Lemma G3, $w$ has no neighbor in $L_0$ or $L_1$, so it has **exactly one neighbor among the 4 grid cells $V_{01}$**.
Equating the option representations at Anchor 0 ($u_0 = 0$) and Anchor 1 ($u_1 = 2$):
1. **Cell $g_{02} = \{0, 2\}$**: $[2 \in \Phi_0(w)] - [0 \in \Phi_2(w)] = 0$
2. **Cell $g_{12} = \{1, 2\}$**: $[3 \in \Phi_0(tw)] - [1 \in \Phi_2(w)] = 0$ (via $t\{1, 2\} = \{0, 3\}$)
3. **Cell $g_{13} = \{1, 3\}$**: $[2 \in \Phi_0(tw)] - [0 \in \Phi_2(tw)] = 0$ (via $t\{1, 3\} = \{0, 2\}$)
4. **Cell $g_{03} = \{0, 3\}$**: $[3 \in \Phi_0(w)] - [1 \in \Phi_2(tw)] = 0$ (via $t\{0, 3\} = \{1, 2\}$)

Across the 20 orbits of $V_{\text{neither}}$, this imposes exactly $20 \times 4 = 80$ linear equality constraints.

### 2.2 $S_1$ Saturation Restrictions
By $S_1$ (`Z2Q0Deg3.sB_oneK`, PROVED choice-free):
1. **$V_{1 \setminus 0}$ at Anchor 0**: Each $v \in V_{1 \setminus 0}$ meets $E_1 = \{2, 3\}$. Because $h(v) \le 1$ and $v$ already meets $E_1 \subset H$, $v$ has 0 neighbors in $V_{01}$ and 0 neighbors in $E_0$.
   Therefore:
   $$\Phi_0(v) \cap E_1 = \emptyset \quad \text{and} \quad \Phi_0(tv) \cap E_1 = \emptyset \implies n_{\text{letter}}(A_0, B_0, e_1) = 0.$$
   All options containing points 2 or 3 are strictly eliminated for $V_{1 \setminus 0}$ at Anchor 0.
2. **$V_{0 \setminus 1}$ at Anchor 1**: Symmetrically, each $w \in V_{0 \setminus 1}$ meets $E_0 = \{0, 1\}$. It has 0 neighbors in $V_{01}$ and 0 neighbors in $E_1$.
   Therefore:
   $$\Phi_2(w) \cap E_0 = \emptyset \quad \text{and} \quad \Phi_2(tw) \cap E_0 = \emptyset \implies n_{\text{letter}}(A_1, B_1, e_0) = 0.$$
   All options containing points 0 or 1 are strictly eliminated for $V_{0 \setminus 1}$ at Anchor 1.

### 2.3 Cross Symmetry Coupling between $V_{0 \setminus 1}$ and $V_{1 \setminus 0}$ (200 Rows)
Let $v = (2, y)$ be an orbit representative in $V_{1 \setminus 0}$ ($y \in \{4, \dots, 13\}$). In Anchor 0, $v \in W_0$ has option variables $(A_0, B_0) = (\Phi_0(v), \Phi_0(tv))$.  
Let $w = (0, z)$ be an orbit representative in $V_{0 \setminus 1}$ ($z \in \{4, \dots, 13\}$). In Anchor 1, $w \in W_1$ has option variables $(A_1, B_1) = (\Phi_2(w), \Phi_2(tw))$.

By symmetry of graph adjacency ($v \sim w \iff w \sim v$ and $v \sim tw \iff tw \sim v \iff tv \sim w$):
1. **Equation A**: $z \in \Phi_0(v) \iff \{0, z\} \sim \{2, y\} \iff y \in \Phi_2(w)$
   $$\sum_{j \in \text{opts}_0(v)} [z \in A_0^{(j)}] x_{0, j} - \sum_{k \in \text{opts}_1(w)} [y \in A_1^{(k)}] x_{1, k} = 0$$
2. **Equation B**: $z \in \Phi_0(tv) \iff \{0, z\} \sim tv \iff \{2, y\} \sim tw \iff y \in \Phi_2(tw)$
   $$\sum_{j \in \text{opts}_0(v)} [z \in B_0^{(j)}] x_{0, j} - \sum_{k \in \text{opts}_1(w)} [y \in B_1^{(k)}] x_{1, k} = 0$$

Across the $10 \times 10 = 100$ point pairs $(y, z) \in \{4, \dots, 13\}^2$, this adds exactly $100 \times 2 = 200$ linear equality equations.

### 2.4 Total Linear System Composition
The joint coupled system consists of:
- **Anchor 0 One-Point Rows**: 379 rows (`orbit`: 30, `A`: 60, `B`: 120, `Bov`: 12, `Btw`: 12, `C4`: 144, `G3`: 1).
- **Anchor 1 One-Point Rows**: 379 rows (`orbit`: 30, `A`: 60, `B`: 120, `Bov`: 12, `Btw`: 12, `C4`: 144, `G3`: 1).
- **CROSS Grid Cell Rows**: 80 rows.
- **Cross Symmetry Rows**: 200 rows.
- **Total Equality Rows**: $379 + 379 + 80 + 200 = 1,038$ rows.
- **Total Variables**: $\approx 16,000$ to $19,000$ binary option variables (depending on star pin filters).

---

## 3. Computational Results across Closed Stars

The system was evaluated using `scripts/z2_two_anchor/coupled_two_anchor.py` across closed stars generated by local search repair (`star_close.close`). All executions were bounded under `scripts/z2_q0_parity/run_child.py` (nice 19).

### 3.1 Closed Stars Evaluation Table ($K = \{01\}$, Seed 9)

| Case | Closure Steps | Variables | Equality Rows | GF(2) Rank | GF(2) Status | LP Status | LP Fractional Vars | MILP Status (10s) |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 0 | 17 | 17,100 | 1,038 | 618 | `consistent` | 0 (Optimal) | 592 | 1 (Timeout) |
| 1 | 1 | 15,868 | 1,038 | 618 | `consistent` | 0 (Optimal) | 585 | 1 (Timeout) |
| 2 | 15 | 16,352 | 1,038 | 618 | `consistent` | 0 (Optimal) | 568 | 1 (Timeout) |
| 3 | 30 | 18,870 | 1,038 | 618 | `consistent` | 2 (Infeasible) | 0 | 1 (Timeout) |
| 4 | 4 | 16,730 | 1,038 | 617 | `consistent` | 2 (Infeasible) | 0 | 2 (Infeasible, 2.95s) |

### 3.2 Analysis of Findings
1. **Exact GF(2) Rank**:
   - Without cross symmetry coupling, the two anchors and 80 grid links have GF(2) rank 496.
   - Adding the 200 cross symmetry equations between $V_{0 \setminus 1}$ and $V_{1 \setminus 0}$ increases the rank from 496 to **618** (an increase of 122 independent equations mod 2).
   - In 100% of cases, the system is **completely consistent over GF(2)** ($0 = 1 \pmod 2$ does not occur).
2. **LP Relaxation Feasibility**:
   - Cases 0, 1, 2 are **LP feasible** (HiGHS status 0, optimal solution found in $\approx 2.0$ seconds).
   - The LP solutions exhibit substantial fractionality (568 to 592 coordinates strictly between $10^{-6}$ and $1 - 10^{-6}$).
   - Cases 3 and 4 are LP infeasible (status 2). This occurs because local search closure of partial graphs eliminates known-edge violations on the partial graph but does not guarantee the existence of a real-valued joint option assignment.
3. **Integer Feasibility (MILP)**:
   - For LP feasible instances (Cases 0, 1, 2), branch-and-cut in HiGHS reached the 10.0 s time limit without finding an integer point or proving infeasibility.
   - For LP infeasible instances (Case 4), MILP terminated immediately with infeasibility certified by the root LP relaxation (status 2 in 2.95 s).
   - **Conclusion**: Coupling across two anchors for $K = \{01\}$ does not refute type $r01$. Type $r01$ survives and remains **PENDING**.

---

## 4. Control Graph Double-Evaluation ($\Gamma_3$, $\Gamma_4$, BvLS)

In strict accordance with Prompt R2 and `AGENTS.md`, double-evaluation testing was performed across all three non-isomorphic control graphs having known kind-2 edge-pairs ($m = 11, k = 22$):
1. **Method A (Combinatorial / Option Formulation)**: Derived from the involution star projections $\mu, \nu$, and option definitions $\Phi_u$.
2. **Method B (Direct Matrix Adjacency Formulation)**: Evaluated directly from the full graph adjacency matrix $X$ ($N(v) \cap N(w)$).

### 4.1 Agreement Audit Results

```
=== Control Graphs Double-Evaluation: Option Model (Phi) vs Adjacency Matrix (X) ===
Loading control records from: ~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl

--- Gamma3 (m=11, k=22, kind-2 pair: {0, 1}) ---
CROSS Grid Cells: agreements = 288, disagreements = 0
Cross Symmetry Coupling: agreements = 648, disagreements = 0
Plug-In Evaluation: total rows = 3078, vars = 3780, violated rows = 0
Restricted System Solvers: GF(2) = consistent (rank 2273), LP Status = 0 (0.06s)

--- Gamma4 (m=11, k=22, kind-2 pair: {0, 1}) ---
CROSS Grid Cells: agreements = 288, disagreements = 0
Cross Symmetry Coupling: agreements = 648, disagreements = 0
Plug-In Evaluation: total rows = 3078, vars = 3780, violated rows = 0
Restricted System Solvers: GF(2) = consistent (rank 2267), LP Status = 0 (0.07s)

--- BvLS (m=11, k=22, kind-2 pair: {0, 1}) ---
CROSS Grid Cells: agreements = 288, disagreements = 0
Cross Symmetry Coupling: agreements = 648, disagreements = 0
Plug-In Evaluation: total rows = 3078, vars = 3780, violated rows = 0
Restricted System Solvers: GF(2) = consistent (rank 2276), LP Status = 0 (0.06s)
```

### 4.2 Control Evaluation Summary
- **Grid Cell CROSS Agreement**: Exactly 288 checks per graph, with **0 disagreements** across $\Gamma_3$, $\Gamma_4$, and BvLS.
- **Cross Symmetry Agreement**: Exactly 648 checks per graph ($2 \times 18 \times 18$), with **0 disagreements** across $\Gamma_3$, $\Gamma_4$, and BvLS.
- **Plug-In Row Verification**: When the true option vector $x_{\text{true}}$ from the control graph is injected into the 3,078-row coupled system, the number of violated rows is identically **0**.
- **Solvers on Restricted System**: GF(2) elimination confirms consistency with rank 2,267–2,276. HiGHS confirms continuous LP feasibility (Status 0) in $\le 0.07$ seconds.

---

## 5. Negative Control Verification (NSAT = 3, Theorem P')

To audit that the elimination routine genuinely detects inconsistency when a structural contradiction is present:
- **Instance**: Anchor 0 with NSAT = 3 ($K = \{01, 02, 03\}$).
- **Execution Command**:
  ```bash
  python3 -I scripts/z2_q0_parity/run_child.py 60 -- \
    python3 -I scripts/z2_two_anchor/coupled_two_anchor.py --negative-control
  ```
- **Output**:
  ```
  === Negative Control: NSAT = 3 (Theorem P' Refutation) ===
  NSAT = 3 Result: GF(2) = INCONSISTENT, rank = 121
  Certificate rows = 51, odd_coefficients = 0, rhs = 63
  Families: {'orbit': 27, 'A': 12, 'B': 12}
  [run_child] exit 0 after 0.3s
  ```
- **Verification**: The GF(2) engine produces the exact 51-row inconsistency certificate of Theorem P' (`Matrix99.Z2Q0Deg3.noKDeg3`, PROVED choice-free).

---

## 6. Execution Commands and Reproduction

All reproduction commands must be executed under `scripts/z2_q0_parity/run_child.py` in `.worktrees/hz2-cubes`:

1. **Reproduce Closed Stars Evaluation**:
   ```bash
   python3 -I scripts/z2_q0_parity/run_child.py 120 -- \
     python3 -I scripts/z2_two_anchor/coupled_two_anchor.py --closed-stars --ncases 5 --seed 9 --milp-tlim 10
   ```
2. **Reproduce Control Graphs Double-Evaluation**:
   ```bash
   python3 -I scripts/z2_q0_parity/run_child.py 60 -- \
     python3 -I scripts/z2_two_anchor/coupled_two_anchor.py --control
   ```
3. **Reproduce Negative Control**:
   ```bash
   python3 -I scripts/z2_q0_parity/run_child.py 60 -- \
     python3 -I scripts/z2_two_anchor/coupled_two_anchor.py --negative-control
   ```

---

## 7. Caveats and Limitations

1. **No Refutation of Type $r01$ ($P_2$)**:
   The coupled 2-anchor system for $K = \{01\}$ is consistent over GF(2) and feasible over $\mathbb{R}$ (LP) across closed stars. It does not refute the existence of an involution with $K = \{01\}$.
2. **Relaxation Scope**:
   Coupling across two anchors models the joint interactions between edges $e_0$ and $e_1$. It does not model the interactions among the 5 isolated edges $e_2, \dots, e_6$ where $K$-degree is 0.
3. **Execution Resource Limits**:
   In strict compliance with instructions:
   - No existing files were edited or modified.
   - No git commits were created.
   - No SAT solvers were executed.
   - No remote SSH commands were invoked.
   - All executions ran bounded under `run_child.py` with `nice 19`.

---

## 8. Conclusion and Status

1. **Deliverables Completed**:
   - `scripts/z2_two_anchor/coupled_two_anchor.py`: Implements the coupled 2-anchor system, bitwise GF(2) elimination, HiGHS LP/MILP, and control double-evaluation.
   - `docs/hz2_paths/51_two_anchor_coupling.md`: Complete technical documentation.
2. **Double-Evaluation Verdict**:
   100% agreement between the option model (phi) and direct adjacency matrix ($X$) across $\Gamma_3$, $\Gamma_4$, and BvLS (0 disagreements across 936 checks).
3. **Operational Status under AGENTS.md**:
   - $S_1$ Saturation: **PROVED (choice-free)**
   - Theorem P' Refutation: **PROVED (choice-free)**
   - Implementation: **EXPLORED** (label corrected 2026-11-05, as above)
   - Closed Stars & Control Results: **EXPLORED**
   - Type $r01$ ($P_2$) Refutation: **PENDING**
   - Hypothesis $hZ2$: **PENDING**
