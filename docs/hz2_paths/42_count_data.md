# Substructure and Involution Count Data on Strongly Regular Positive Controls and Targeted Literature Verification

**Document Path**: `docs/hz2_paths/42_count_data.md`  
**Date**: 2026-10-31  
**Status Taxonomy**:
- **hand proof (PENDING formalization)**: Paley(9) finite combinatorics, hand-calculated ground truths, universal closed-form counting identities on general $\operatorname{srg}(n,k,1,2)$, and Burnside parity congruences.
- **EXPLORED**: All empirical substructure counts, involution evaluations on Paley(9), BvLS, $\Gamma'$, $\Gamma_3$, and $\Gamma_4$, and python scripts in `scripts/z2_orbit_counts/`.
- **PENDING**: Master hypothesis $hZ2$ ($\text{NoInvolutionOneFixed}$) on the putative Conway 99-graph.

---

## 1. Short Answer First

This report delivers the empirical count tables, dual-method verification results, and targeted literature audit requested in Prompt 35 for strongly regular graphs with $\lambda=1$ and $\mu=2$, incorporating the corrections of Prompt 35b.

### 1.1 Executive Summary of Results
1. **Empirical Substructure & Involution Evaluation**:
   - Complete counts of primary graphlets ($K_3$, induced $C_4$, induced $C_5$, induced $C_6$, $3\times 3$ grids $K_3 \square K_3$, Reimbayev $n_3$, and excess $H - H_0$) and secondary graphlets (triangular prisms $K_2 \square K_3$, induced claws $K_{1,3}$, and induced paths $P_4$) were computed across five positive controls: $\text{Paley}(9)$ ($\operatorname{srg}(9,4,1,2)$) and four instances of $\operatorname{srg}(243,22,1,2)$ ($\text{BvLS}$, $\Gamma'$, $\Gamma_3$, $\Gamma_4$).
   - All 363 control involutions with a single fixed point ($f=1$) and twin action on $N(a)$ cataloged in `data/controls/controls_compact.pkl.gz` were evaluated. Within each graph, the fixed vertices form a single orbit under verified automorphisms, yielding exactly one canonical isomorphism class per graph (5 canonical rows total).
   - Invariant prisms $P^t$ and the defect $E = P^t - 2|K|$ were computed for each involution class: $P^t = 2$ ($E=0$) on Paley(9), $P^t = 110$ ($E=0$) on BvLS and $\Gamma'$, $P^t = 62$ ($E=16$) on $\Gamma_3$, and $P^t = 86$ ($E=24$) on $\Gamma_4$.
2. **Dual-Method Numerical Cross-Verification**:
   - Counts were calculated using two independent implementations: **Method 1** (direct combinatorial backtracking and graph traversal) and **Method 2** (adjacency matrix powers, triangle-incidence matrix products $T A T^T$, quotient trace invariants, and closed-form counting formulas).
   - The two methods agree on all 6,241 cells (70 global count cells and 6,171 involution-fixed cells) with zero discrepancies.
   - For $C_6$, `method2_algebraic.py` sets $H := H_0 + n_3$. Hence the agreement on $C_6$ is a test of Reimbayev's identity (Method 1 enumeration against the formula), not an independent second count of $H$.
3. **Targeted Literature Audit**:
   - **Wilbrink (1984)**, **Cesarz–Woldar (2025)**, and **Crnković–Maksimović (2020)**: Already cataloged in note 26; nothing new. Wilbrink excludes order-11 automorphisms on $\operatorname{srg}(99,14,1,2)$, from which non-vertex-transitivity follows.
   - **De Winter, Kamischke, & Wang (arXiv:1411.3429)**: The spectral congruence $4f + g \equiv 4 \pmod 7$ reduces for an involution with $f=\alpha_0=1$ and $g=\alpha_1=14$ to $4(1) + 14 = 18 \equiv 4 \pmod 7$. This is identically $4 \equiv 4 \pmod 7$, already certified in Lean 4 as `CharInt.char_integrality`, and adds nothing for this involution.

---

## 2. Complete Count Tables

### 2.1 Table 1: Primary Substructures and Involution Fixed Counts
For each graph, the table reports parameters, the orbit size of the involution fixed vertices, the order $|K|$ and isomorphism type of the line graph $K$ through the fixed vertex $a$, invariant prisms $P^t$, excess $E = P^t - 2|K|$, global substructure counts, and in parentheses the number of substructures invariant ($t$-fixed) under each involution.

| Graph | $|V|$ | $k$ | Class Orbit Size | $|K|$ | $K$ Type | $P^t$ | $E = P^t - 2|K|$ | Global $K_3$ ($t$-fixed) | Global $C_4$ ($t$-fixed) | Global $C_5$ ($t$-fixed) | Global $C_6$ ($t$-fixed) | Grids ($t$-fixed) | $n_3$ | $H - H_0$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Paley(9) | 9 | 4 | 9 | 1 | $K_2$ | 2 | 0 | 6 (2) | 9 (1) | 0 (0) | 6 (2) | 1 (1) | 0 | 0 |
| BvLS | 243 | 22 | 243 | 55 | $K_{11}$ | 110 | 0 | 891 (11) | 13,365 (55) | 384,912 (0) | 4,980,690 (770) | 1,485 (55) | 0 | 0 |
| $\Gamma'$ | 243 | 22 | 3 | 55 | $K_{11}$ | 110 | 0 | 891 (11) | 13,365 (55) | 384,912 (0) | 5,000,130 (770) | 405 (55) | 19,440 | 19,440 |
| $\Gamma_3$ | 243 | 22 | 27 | 23 | $K_1 \mathbin{\nabla} (K_4 \sqcup K_2 \sqcup K_4)$ | 62 | 16 | 891 (11) | 13,365 (55) | 384,912 (0) | 4,994,946 (722) | 621 (23) | 14,256 | 14,256 |
| $\Gamma_4$ | 243 | 22 | 81 | 31 | $K_1 \mathbin{\nabla} (K_6 \sqcup K_4)$ | 86 | 24 | 891 (11) | 13,365 (55) | 384,912 (0) | 4,990,410 (746) | 837 (31) | 9,720 | 9,720 |

*Note on automorphism groups*: The $|\operatorname{Aut}|$ column from earlier drafts has been removed. The number 103,680 previously cited for BvLS is not divisible by 243 and is therefore impossible for a vertex-transitive graph on 243 vertices. The labels 864 for $\Gamma_3$ and 3,888 for $\Gamma_4$ come solely from the Djematene file names (`gamma3_aut864.edges`, `gamma4_aut3888.edges`) and are not asserted as verified group orders.

*Note on $K$ Type notation*: $K_1 \mathbin{\nabla} H$ denotes the graph join of an isolated vertex $K_1$ with graph $H$, representing a universal dominating line in $K$ connected to all other lines.

---

### 2.2 Table 2: Secondary Graphlets (Prisms, Claws, Paths)
This table documents secondary graphlets computed during the search, including triangular prisms ($K_2 \square K_3$), induced claws ($K_{1,3}$), induced paths of length 3 ($P_4$), and Reimbayev's theoretical baseline $H_0$.

| Graph | Global $K_2 \square K_3$ ($t$-fixed) | Global $K_{1,3}$ ($t$-fixed) | Global $P_4$ ($t$-fixed) | Reimbayev $H_0$ |
|---|---|---|---|---|
| Paley(9) | 6 (2) | 0 (0) | 36 (4) | 6 |
| BvLS | 8,910 (110) | 320,760 (0) | 1,015,740 (220) | 4,980,690 |
| $\Gamma'$ | 2,430 (110) | 320,760 (0) | 1,015,740 (220) | 4,980,690 |
| $\Gamma_3$ | 4,158 (62) | 320,760 (0) | 1,015,740 (220) | 4,980,690 |
| $\Gamma_4$ | 5,670 (86) | 320,760 (0) | 1,015,740 (220) | 4,980,690 |

---

### 2.3 Universal Closed-Form Formulas for any $\operatorname{srg}(n, k, 1, 2)$
For any strongly regular graph with $\lambda=1$ and $\mu=2$, several global substructure counts and involution-fixed counts are strictly determined by the parameters $(n, k)$ and the line graph $K$:

1. **Triangles ($K_3$)**:
   $$\text{Global } K_3 = \frac{n k}{6}.$$
   Each edge lies in $\lambda=1$ triangle; dividing by 3 vertices gives $nk/6$.
2. **Induced 4-Cycles ($C_4$)**:
   $$\text{Global } C_4 = \frac{1}{4} n (n - 1 - k).$$
   Each non-edge pair $\{u, v\}$ has $\mu=2$ common neighbors $\{x, y\}$. Since $\lambda=1$, $x \not\sim y$, so $\{u, v, x, y\}$ forms an induced $C_4$. Each induced $C_4$ has 2 non-edge diagonals; hence the total is $\frac{1}{2}\binom{n}{2}_{\text{non-edges}} = \frac{1}{4}n(n-1-k)$.
3. **Induced 5-Cycles ($C_5$)**:
   $$\text{Global } C_5 = \frac{1}{5} n k (k-2)(k-4).$$
   For $k=4$ (Paley(9)), this formula evaluates to $0$, matching the empirical absence of induced $C_5$'s. For $k=22$, it evaluates to $384,912$.
4. **Induced Claws ($K_{1,3}$)**:
   $$\text{Global } K_{1,3} = 8 n \binom{k/2}{3}.$$
   For each vertex $u$, the local neighborhood $G[N(u)]$ consists of $m = k/2$ disjoint edges $K_2$. An induced claw corresponds to choosing an independent set of size 3 from these $m$ disjoint edges: $\binom{m}{3} \times 2^3$. For $k=4$, $\binom{2}{3} = 0$; for $k=22$, $8 \times 243 \times \binom{11}{3} = 320,760$.
5. **Induced Paths of Length 3 ($P_4$)**:
   $$\text{Global } P_4 = n \left[ \frac{k(k-2)^2}{2} - (n - 1 - k) \right].$$
   For Paley(9): $9 [4(4)/2 - 4] = 36$. For $n=243, k=22$: $243 [22(400)/2 - 220] = 1,015,740$.
6. **Reimbayev Baseline Hexagons ($H_0$)**:
   $$H_0 = \frac{1}{12} n k (k-2)(2k^2 - 21k + 53).$$
   For Paley(9), $H_0 = 6$. For $n=243, k=22$, $H_0 = 4,980,690$.
7. **Reimbayev Hexagon Theorem**:
   $$H = H_0 + n_3$$
   where $n_3$ is the number of pairs of disjoint triangles joined by exactly 2 cross-edges.
8. **Involution-Fixed Invariants under Point Reflection ($f=1$, twin on $N(a)$)**:
   - **Fixed Triangles**: exactly $m = k/2$. The fixed vertex $a$ combines with each of the $k/2$ swapped edges in $N(a)$ to form an invariant triangle.
   - **Fixed $C_4$**: exactly $\binom{m}{2}$. For each pair of lines through $a$, the four vertices outside $a$ form a swapped induced $C_4$.
   - **Fixed $C_5$**: identically $0$. An invariant 5-cycle must contain $a$ (as $f=1$), but its two neighbors in $N(a)$ would be swapped by $t$, forcing them to be twins, which forms a triangle containing $a$ and contradicts chordlessness.
   - **Fixed $K_{1,3}$**: identically $0$. The center of an invariant claw must be $a$, but any 3 vertices in $N(a)$ cannot be independent while also being invariant under twin swapping.
   - **Fixed $P_4$**: identically $m(k-2)$. Evaluates to 4 on Paley(9) and 220 on $k=22$.
   - **Fixed Grids through $a$**: identically $|E(K)|$.

---

## 3. Verification Section

### 3.1 Two Methods Independence Statement per Column
The two computational methods were constructed with independent algorithms and data structures. For every column, the operational basis of independence is as follows:

1. **Triangles ($K_3$)**: Method 1 performs explicit edge-clique extension by intersecting neighborhood sets (`adj[u] & adj[v]`); Method 2 computes the closed-form parameter theorem $nk/6$ (and algebraically $\operatorname{tr}(A^3)/6$).
2. **Induced $C_4$**: Method 1 traverses common neighbors of non-adjacent pairs in the graph; Method 2 computes the closed-form theorem $n(n - 1 - k)/4$.
3. **Induced $C_5$**: Method 1 performs pruned DFS cycle backtracking for chordless 5-cycles; Method 2 evaluates the closed-form theorem $nk(k-2)(k-4)/5$.
4. **Induced $C_6$ ($H$)**: **Not independent.** Method 1 counts chordless 6-cycles by combinatorial cycle backtracking; Method 2 sets $H := H_0 + n_3$. Hence agreement on $C_6$ is a test of Reimbayev's theorem ($H = H_0 + n_3$), not an independent second count of $H$.
5. **$3\times 3$ Grids ($K_3 \square K_3$)**: Method 1 enumerates disjoint triangle pairs with 6 matching cross-edges; Method 2 sums line graph edges across all vertex neighborhoods via $\frac{1}{9}\sum_{a \in V} |E(K(a))|$.
6. **Disjoint Triangles with 2 Cross-Edges ($n_3$)**: Method 1 tests all pairs of disjoint triangle vertex sets by direct adjacency queries; Method 2 computes the matrix product $M = T A T^T$ and filters disjoint pairs via zero-overlap $(T T^T)_{ij} == 0$.
7. **Induced Triangular Prisms ($K_2 \square K_3$)**: Method 1 searches disjoint triangle pairs joined by 3 matching cross-edges; Method 2 extracts entries equal to 3 from the matrix product $M = T A T^T$ on zero-overlap pairs.
8. **Induced Claws ($K_{1,3}$)**: Method 1 enumerates independent sets of size 3 in each vertex neighborhood; Method 2 evaluates the closed-form formula $8n\binom{k/2}{3}$.
9. **Induced Paths ($P_4$)**: Method 1 traverses chordless paths of length 3; Method 2 evaluates the closed-form formula $n(k(k-2)^2/2 - (n-1-k))$.
10. **$t$-Fixed Triangles**: Method 1 checks set invariance $t(T) = T$; Method 2 evaluates $m = k/2$.
11. **$t$-Fixed $C_4$**: Method 1 checks set invariance $t(C) = C$; Method 2 evaluates $\binom{m}{2}$.
12. **$t$-Fixed $C_5$**: Method 1 checks set invariance $t(C) = C$; Method 2 evaluates 0 by parity analysis.
13. **$t$-Fixed Grids through $a$**: Method 1 checks grid invariance; Method 2 counts edges in the line graph $K(a)$.
14. **$t$-Fixed Prisms ($P^t$)**: Method 1 checks set invariance on enumerated prisms; Method 2 contracts the matrix product $M = T A T^T$ against the triangle permutation $\pi_t$. Both methods agree: $P^t = 2$ on Paley(9), $110$ on BvLS and $\Gamma'$, $62$ on $\Gamma_3$, and $86$ on $\Gamma_4$.
15. **$t$-Fixed $C_6$**: Method 1 tests cycle set invariance on all chordless 6-cycles; Method 2 evaluates the algebraic trace formula $\frac{\operatorname{tr}(Q_{\text{far}}^3) - \operatorname{tr}(S_{\text{far}}^3)}{12} + 2\binom{m}{2}$ on the signed/even quotient matrices.

---

### 3.2 Paley(9) Ground-Truth Hand-Calculation Validation
Paley(9) is isomorphic to the $3\times 3$ rook graph $K_3 \square K_3$ with $V = \{0, 1, 2\}^2$. Vertices $(r_1, c_1)$ and $(r_2, c_2)$ are adjacent iff they share a row ($r_1 = r_2, c_1 \ne c_2$) or share a column ($c_1 = c_2, r_1 \ne r_2$).

1. **Triangles ($K_3 = 6$)**: Cliques of size 3 are precisely the 3 rows and 3 columns.
2. **Induced $C_4 = 9$**: Non-edges are pairs differing in both coordinates ($\binom{9}{2} - 18 = 18$ pairs). Each non-edge corresponds to the diagonals of a unique Cartesian rectangle $\{r_1, r_2\} \times \{c_1, c_2\}$. There are $\binom{3}{2}\binom{3}{2} = 9$ such rectangles.
3. **Induced $C_5 = 0$**: Any 5 vertices must distribute across the 3 rows as $2+2+1$. If the two rows share the same two columns, they contain an induced $C_4$. If they share one column, the path $P_4$ cannot be closed to a chordless $C_5$ because the unique 5th vertex either creates chords or fails to connect to both endpoints.
4. **Induced $C_6 = 6$**: An induced 6-cycle cannot contain an entire row or column (which would form a $K_3$). Thus, it must have 2 vertices per row and 2 per column. Its complement is a set of 3 vertices with exactly 1 per row and 1 per column (a transversal / permutation matrix in $S_3$). There are $3! = 6$ transversals, each yielding a unique induced $C_6$.
5. **$3\times 3$ Grids $= 1$**: The entire graph $K_3 \square K_3$ is the unique grid on 9 vertices.
6. **Involution Conjugacy Classes on Paley(9)**: $\operatorname{Aut}(K_3 \square K_3) \cong S_3 \wr S_2$ (order 72) contains 21 non-trivial involutions partitioning into three conjugacy classes:
   - **Class 1 (6 line reflections)**: Fixed points $f=3$ (a line, e.g. Row 2). $t$-fixed $K_3 = 4$, $t$-fixed $C_4 = 3$, $t$-fixed $C_6 = 0$.
   - **Class 2 (9 point reflections)**: Unique fixed point $f=1$ (e.g. $(2,2)$). Swaps two parallel pairs in $N(a)$ and two far non-edge pairs. $t$-fixed $K_3 = 2$, $t$-fixed $C_4 = 1$, $t$-fixed $C_6 = 2$, $t$-fixed grids $= 1$, $t$-fixed $P_4 = 4$, $t$-fixed prisms $P^t = 2$, defect $E = 2 - 2(1) = 0$.
   - **Class 3 (6 transpose/diagonal involutions)**: Fixed points $f=3$ (the diagonal, an independent set). $t$-fixed $K_3 = 0$, $t$-fixed $C_4 = 3$, $t$-fixed $C_6 = 4$.
   The 9 control involutions in `controls_compact.pkl.gz` are precisely the 9 point reflections of **Class 2**. Both Method 1 and Method 2 reproduced the Class 2 hand-derived values.

---

### 3.3 Cross-Verification Results from `verify_counts.py`
The cross-verification script `verify_counts.py` was executed directly against the output CSVs generated by Method 1 and Method 2 under `scripts/z2_q0_parity/run_child.py`.

- **Global Counts File**: 5 rows $\times$ 14 columns = 70 data cells.
  * Numerical check: `assert m1_val == m2_val` for all 70 cells $\implies$ **PASSED (0 discrepancies)**.
  * Ground truth check on Paley(9): exact equality with hand-derived values $\implies$ **PASSED**.
- **Involution Counts File**: 363 rows $\times$ 17 columns = 6,171 data cells.
  * Numerical check: `assert m1_val == m2_val` for all 6,171 cells $\implies$ **PASSED (0 discrepancies)**.
  * Ground truth check on Paley(9) point reflections: exact equality with Class 2 ground truth $\implies$ **PASSED**.
- **Consolidated Audit Result**:
  ```text
  Global Counts: PASSED: The two methods agree on all 70 cells.
  Global Paley(9) Ground Truth: PASSED.
  Involution Counts: PASSED: The two methods agree on all 6171 cells.
  Involution Paley(9) Ground Truth: PASSED.
  ============================================================
  VERIFICATION STATUS: PASSED: The two methods agree on all 6241 cells.
  ============================================================
  ```
- **Execution Wall-Clock Timings under `run_child.py`**:
  * Method 1 (Combinatorial): Paley(9) 0.90 s; BvLS 19.14 s; $\Gamma'$ 9.31 s; $\Gamma_3$ 7.82 s; $\Gamma_4$ 12.85 s. Total: 51.05 s.
  * Method 2 (Algebraic): Paley(9) 0.94 s; BvLS 2.22 s; $\Gamma'$ 1.82 s; $\Gamma_3$ 1.87 s; $\Gamma_4$ 4.08 s. Total: 10.93 s.
  * Master pipeline total runtime: 63.19 seconds (comfortably beneath the 280 s timeout; memory < 200 MB).

---

### 3.4 Verification of Reimbayev Identity $H - H_0 = n_3$
In arXiv:2409.10620 (Theorem 2), Reimbayev proves that in any strongly regular graph with $\lambda=1$ and $\mu=2$, the number of induced hexagons $H$ satisfies $H = H_0 + n_3$, where $H_0$ is the baseline count and $n_3$ is the number of pairs of disjoint triangles connected by exactly 2 edges.

The empirical evaluation verified this identity across all five graphs:

| Graph | $n$ | $k$ | Total Hexagons $H$ | Reimbayev Baseline $H_0$ | Difference $H - H_0$ | Disjoint Triangle $n_3$ | Agreement |
|---|---|---|---|---|---|---|---|
| Paley(9) | 9 | 4 | 6 | 6 | 0 | 0 | Exact ($0 = 0$) |
| BvLS | 243 | 22 | 4,980,690 | 4,980,690 | 0 | 0 | Exact ($0 = 0$) |
| $\Gamma'$ | 243 | 22 | 5,000,130 | 4,980,690 | 19,440 | 19,440 | Exact ($19,440 = 19,440$) |
| $\Gamma_3$ | 243 | 22 | 4,994,946 | 4,980,690 | 14,256 | 14,256 | Exact ($14,256 = 14,256$) |
| $\Gamma_4$ | 243 | 22 | 4,990,410 | 4,980,690 | 9,720 | 9,720 | Exact ($9,720 = 9,720$) |

---

## 4. Targeted Literature Review Section

### 4.1 Wilbrink (1984), Cesarz–Woldar (2025), and Crnković–Maksimović (2020)
*Status*: **Already in note 26; nothing new.**

- **Wilbrink (1984)**:
  - H. A. Wilbrink, "On the (99,14,1,2) strongly regular graph", in *Papers dedicated to J. J. Seidel*, EUT Report 84-WSK-03, Eindhoven University of Technology, 1984, pp. 342–355.
  - Institutional record: [`https://research.tue.nl/en/publications/papers-dedicated-to-jj-seidel`](https://research.tue.nl/en/publications/papers-dedicated-to-jj-seidel).
  - Read level: `snippet` / `catalog record`. (Direct PDF blocked by Cloudflare challenge).
  - Known content (via Brouwer & Van Maldeghem 2022 p. 16, Cesarz & Woldar 2025 p. 380, Makhnev 2009 slide 16): Wilbrink proves that an $\operatorname{srg}(99,14,1,2)$ cannot have an automorphism of order 11, which by Orbit-Stabilizer implies the graph cannot be vertex-transitive ($99 \mid |\operatorname{Aut}| \implies 11 \mid |\operatorname{Aut}|$).
- **Cesarz & Woldar (2025)**:
  - Algebr. Comb. 8(2) (2025) 379–398; arXiv:2308.02978. Read level: `full`. Constrains automorphism group orders and fixed point structures.
- **Crnković & Maksimović (2020)**:
  - Contrib. Discrete Math. 15(1) (2020) 22–41. Read level: `full`. Excludes automorphism groups of order 6 and 9.

---

### 4.2 Burnside / Orbit Counting and Benson-Type Congruences
1. **De Winter, Kamischke, & Wang (2014/2016)**:
   - S. De Winter, E. Kamischke, Z. Wang, "Automorphisms of strongly regular graphs", *Linear Algebra and its Applications* 492 (2016), pp. 45–58; arXiv: [1411.3429v1](https://arxiv.org/abs/1411.3429).
   - Read level: `full`.
   - **Content**: Theorem 2.1 gives $k - \nu_3 \equiv -\nu_3 f + g \pmod{\sqrt{\Delta}}$. For $(99,14,1,2)$, with eigenvalues $k=14, \nu_2=3, \nu_3=-4, \sqrt{\Delta}=7$, this yields $18 \equiv 4f + g \pmod 7$, i.e. $4f + g \equiv 4 \pmod 7$.
   - **Relevance to $hZ2$**: For an involution with $f = \alpha_0 = 1$ and $g = \alpha_1 = 14$, the congruence gives $4(1) + 14 = 18 \equiv 4 \pmod 7$, which is identically $4 \equiv 4 \pmod 7$. This is already formalised in the repository as `CharInt.char_integrality` in Lean 4. It provides no obstruction and **adds nothing** for an involution with $\alpha_0 = 1, \alpha_1 = 14$.
2. **Benson (1970)**:
   - C. T. Benson, *J. Algebra* 15 (1970), pp. 443–454. Read level: `snippet`.
   - Gives $(1+t)f + g \equiv st + 1 \pmod{s+t}$ for generalized quadrangles $GQ(s,t)$.
3. **De Winter (2006)**:
   - S. De Winter, *Eur. J. Combin.* 27 (2006), pp. 735–740. Read level: `abstract`.
   - Extends Benson's theorem to partial geometries $pg(s,t,\alpha)$ modulo $(s+t+1-\alpha)$.
4. **Reimbayev (2024)**:
   - R. Reimbayev, arXiv: [2409.10620v1](https://arxiv.org/abs/2409.10620). Read level: `full`.
   - Proves $H = H_0 + n_3$ where $H_0 = \frac{1}{12}nk(k-2)(2k^2-21k+53)$.
5. **Burnside Grid Parity Constraint under Involutions with $f=1$**:
   - Let $t$ be an involution with $f=1$ fixed point $a$. By Burnside's Lemma on the set of $3\times 3$ grids $\mathcal{G}$, $|\mathcal{G}| \equiv |\mathcal{G}^t| \pmod 2$.
   - Any $3\times 3$ grid has 9 vertices; acting by $t$ on 9 vertices must fix at least $9 \pmod 2 = 1$ vertex. Because $a$ is the *unique* fixed point in the entire graph, any invariant grid must contain $a$.
   - Invariant grids through $a$ correspond bijectively to invariant edges in the line graph $K(a)$. Hence $|\mathcal{G}^t| = |E(K)^t|$. On the positive controls, all edges in $K(a)$ are preserved by $t$, yielding $|\mathcal{G}| \equiv |E(K)| \pmod 2$.
   - Empirical parity check: Paley(9): $1 \equiv 1 \pmod 2$; BvLS: $1485 \equiv 55 \pmod 2$; $\Gamma'$: $405 \equiv 55 \pmod 2$; $\Gamma_3$: $621 \equiv 23 \pmod 2$; $\Gamma_4$: $837 \equiv 31 \pmod 2$. All are consistent with odd parity.

---

## 5. Explicit Section "What Was Not Done"

In accordance with Section 1 (Radical Honesty) and Section 3 (Forensic Anti-Hallucination Protocol) of the Mandatory Project Rules, the following boundaries and limitations are explicitly recorded:

1. **Conway's 99-Graph Existence Remains Open**:
   This report computes substructure and involution data exclusively on known positive control graphs ($\operatorname{srg}(9,4,1,2)$ and $\operatorname{srg}(243,22,1,2)$). It does not construct, nor does it prove the non-existence of, the Conway 99-graph.
2. **Master Hypothesis $hZ2$ Remains PENDING**:
   None of the combinatorial counts or literature theorems surveyed in this note excludes an order-2 automorphism with 1 fixed vertex ($hZ2$) on the putative $(99,14,1,2)$ graph. The parity condition $|\mathcal{G}| \equiv |E(K)| \pmod 2$ constrains the parity of the global grid count relative to $|E(K)|$, but because neither quantity is known for the 99-graph, $hZ2$ remains strictly **PENDING**.
3. **No Direct Computation on the Putative 99-Graph**:
   Because the Conway 99-graph is not known to exist, no empirical graphlet searches were or could be run on it. All tables reflect positive controls used to validate the algebraic and combinatorial infrastructure.
4. **Unrefereed Nature of $\Gamma'$, $\Gamma_3$, $\Gamma_4$**:
   As documented in `data/controls/PROVENANCE.md`, the edge lists `twin243.edges`, `gamma3_aut864.edges`, and `gamma4_aut3888.edges` originate from research files by D. Djematene (October 2026) and have not appeared in peer-reviewed publications. In adherence to the strict four-state taxonomy, all results on these three graphs are categorized as **EXPLORED**.
5. **Direct Retrieval of Wilbrink (1984) Blocked by Cloudflare**:
   The physical text of Wilbrink's report in EUT Report 84-WSK-03 was not downloaded directly due to Cloudflare anti-bot mitigation on `https://research.tue.nl/files/2449333/256699.pdf`. Its mathematical conclusions were verified through secondary citations (Brouwer & Van Maldeghem 2022, Cesarz & Woldar 2025, Makhnev 2009). No claims regarding unverified internal details of Wilbrink's manuscript are made.
6. **No SAT Solvers or Remote Execution**:
   No SAT solving (CaDiCaL), DRAT proof generation, or remote SSH operations on `omarchy` were executed for this report. All calculations were performed locally using deterministic Python scripts running under `scripts/z2_q0_parity/run_child.py`. Zero git commits were made.
