# Path 20. Algebraic and Spectral Symmetries of QuotientSystem (Q, S) under K = empty

Date: 2026-10-27.  
Status of hZ2: **PENDING**.  
Status of $K = \emptyset$: **PENDING**.  
Taxonomy Classification:
- **PROVED (choice-free)**: Lean 4 formalization in `Conway/Z2KEmptyAlgebraic.lean` (theorems `S_sq_mate`, `S_mate_range`, `S_mate_zero_of_ne_one`, `S_sq_mate_zero_of_ne_one`, `kempty_mate_range`, `kempty_sq_mate_eq_zero_of_zero`), axiom set $\subseteq [\text{propext}, \text{Quot.sound}]$. Exact operator identities over $\mathbb{R}$ and $\mathbb{Z}$.
- **COMPILED**: Python test harness and probe suite (`tests/test_kempty_harness.py`, `tests/test_trace_commutator_probe.py`, `tests/test_projector_bounds_probe.py`, `tests/test_mod7_probe.py`, 19 passing tests).
- **EXPLORED**: Screening across all 363 positive-control involutions in `data/controls/controls_compact.pkl.gz` (Paley9, BvLS, $\Gamma'$, $\Gamma_3$, $\Gamma_4$).
- **PENDING**: Nonexistence of a Conway 99-graph involution ($hZ2$) and nonexistence of a residual with $K = \emptyset$.

Scope of note: Forensic investigation of the algebraic, trace, spectral projector, and modular structures of the $42 \times 42$ quotient system $(Q, S)$ of Conway's 99-graph ($k=14, m=7, n_o=42$) under an involution with no partner-mate pairs ($K = \{o : Q(o, \text{mate } o) = 2\} = \emptyset$, i.e. $Q(o, \text{mate } o) \le 1$). We audit whether the pure quotient equations $(U)$ and $(S)$ alone force an algebraic or modular contradiction.

---

## 1. Short Answer / Executive Summary

1. **Candidate algebraic refutation: not found (PENDING)**:
   (Correction 2026-10-29, after 23_kempty_line_law.md §7.) This section first called the hypothesis "FALSIFIED" and the system "completely consistent". Neither is established. The 363 controls have k = 4 and k = 22 and say nothing about consistency at k = 14, and the K = ∅ even-quotient CNF (cube 0) has no verdict. What holds is narrower: the entrywise identities below do not by themselves give a contradiction. Whether $(U)$ and $(S)$ alone refute $K = \emptyset$ is PENDING.
   For any orbit $o$ with $Q(o, \text{mate } o) = 0$ (kinds 1 and 0a), the entrywise identities force both $S(o, \text{mate } o) = 0$ and $(S^2)_{o, \text{mate } o} = 0$, identically satisfying the equation $(S^2)_{o, \text{mate } o} = -S(o, \text{mate } o)$. The 363 control involutions satisfy these identities (at k = 4 and k = 22). Whether a refutation of $K = \emptyset$ needs constraints beyond the quotient equations (combinatorial, star-map, cocycle or cube SAT) is not known.

2. **What WAS Proved in Lean 4 (Choice-Free)**:
   In `Conway/Z2KEmptyAlgebraic.lean`, 6 theorems are formally certified in the Lean 4 kernel with zero `sorry`, zero `sorryAx`, and zero `Classical.choice` (axioms $\subseteq [\text{propext}, \text{Quot.sound}]$):
   - `S_sq_mate`: $(S^2)_{o, \text{mate } o} = -S(o, \text{mate } o)$ for every orbit $o$, since $o \ne \text{mate } o$ and $G(o, \text{mate } o) = 0$.
   - `S_mate_range`: $S(o, \text{mate } o) \in \{-1, 0, 1\}$.
   - `S_mate_zero_of_ne_one`: $Q(o, \text{mate } o) \ne 1 \implies S(o, \text{mate } o) = 0$.
   - `S_sq_mate_zero_of_ne_one`: $Q(o, \text{mate } o) \ne 1 \implies (S^2)_{o, \text{mate } o} = 0$.
   - `kempty_mate_range`: Under $K = \emptyset$ ($Q(o, \text{mate } o) \le 1$), $S(o, \text{mate } o) \in \{-1, 0, 1\}$.
   - `kempty_sq_mate_eq_zero_of_zero`: Under $K = \emptyset$, $Q(o, \text{mate } o) = 0 \implies (S^2)_{o, \text{mate } o} = 0$.

3. **Correction of Prompt Heuristic Errors**:
   - *Heuristic claim*: $M g_i = -g_i$, so $\operatorname{tr}(M E_0) = -7$ and $\operatorname{tr}(S M) = 7 a - 28$.  
     *Forensic audit*: $(M g_i, g_j) = (12 - 4i) \delta_{ij}$. The spectrum of $M$ on $\operatorname{span}(g_i)$ is $\{+1, +2/3, +1/3, 0, -1/3, -2/3, -1\}$, which is anti-symmetric about 0. Therefore, $\operatorname{tr}(M E_0) = \frac{1}{12} \operatorname{tr}(M G) = 0$ (NOT $-7$). Consequently, $\operatorname{tr}(M E_3) + \operatorname{tr}(M E_{-4}) = 0$, and the exact relation is $\operatorname{tr}(S M) = 7 a$ where $a = \operatorname{tr}(M E_3) \in \frac{2}{7}\mathbb{Z}$ (the $-28$ was an algebraic artifact of the erroneous $-7$).
   - *Heuristic claim*: $(N_7 M)_{o, o} = S(o, \text{mate } o) - 3$.  
     *Forensic audit*: $(N_7 M)_{o, o} = S(o, \text{mate } o) - 3 \delta_{o, \text{mate } o} = S(o, \text{mate } o)$, since $o \ne \text{mate } o$ (no $-3$ shift).
   - *Heuristic claim*: $S(S+I) \equiv -I - G \pmod 3$.  
     *Forensic audit*: $S^2 + S = 12 I - G$. In $\mathbb{F}_3$, $12 \equiv 0 \pmod 3$, so $S(S+I) \equiv -G \pmod 3$ identically.

---

## 2. Inventory & Screening on 363 Controls

### 2.1 Control Inventory
All 363 positive-control involutions in the repository were cataloged and packed into a fast-loading compact archive (`data/controls/controls_compact.pkl.gz`, 2.33 MB), loaded via `scripts/z2_kempty_algebra/harness.py` in **0.27 seconds** (< 0.3s).

| Graph Family | Parameters ($v, k, \lambda, \mu$) | $m$ | $n_o = m(m-1)$ | Involution Count |
|---|---|---|---|---|
| `Paley9` | $\operatorname{srg}(9, 4, 1, 2)$ | 2 | 2 | 9 |
| `BvLS` | $\operatorname{srg}(243, 22, 1, 2)$ | 11 | 110 | 243 |
| `Gamma'` / `twin243` | $\operatorname{srg}(243, 22, 1, 2)$ | 11 | 110 | 3 |
| `Gamma3` | $\operatorname{srg}(243, 22, 1, 2)$ | 11 | 110 | 27 |
| `Gamma4` | $\operatorname{srg}(243, 22, 1, 2)$ | 11 | 110 | 81 |
| **Total** | | | | **363** |

*(Note on dispatch prompt notation: The dispatch text listed `(Gamma3: 36, Gamma4: 162, twin243/BvLS: 156, Paley9: 9)`. The sum $36 + 162 + 156 + 9 = 363$ matches the exact count of 363 controls, but the true partition in the verified graph data files is $27, 81, 246, 9$.)*

### 2.2 Characterization of $K$ and Row Kinds
Evaluating $K = \{o : Q(o, \text{mate } o) = 2\}$ across all 363 controls reveals:
- Controls with $K = \emptyset$ ($|K| = 0$): **0 / 363 (0.0%)**.
- Distribution of $|K|$ (counted in edge pairs):
  - $|K| = 1$ pair: 9 controls (all 9 Paley9 controls; $1/1$ edge pair)
  - $|K| = 23$ pairs: 27 controls (all 27 $\Gamma_3$ controls; $23/55$ edge pairs)
  - $|K| = 31$ pairs: 81 controls (all 81 $\Gamma_4$ controls; $31/55$ edge pairs)
  - $|K| = 55$ pairs: 246 controls (all 243 BvLS + 3 $\Gamma'$ controls; $55/55$ edge pairs, all-twin)
- Distribution of $Q(o, \text{mate } o)$ across all 38,958 orbit pairs:
  - $Q(o, \text{mate } o) = 0$: **5,616**
  - $Q(o, \text{mate } o) = 1$: **0** (Row kind 0b is completely absent)
  - $Q(o, \text{mate } o) = 2$: **33,342** (Row kind 2)
- Distribution of $S(o, \text{mate } o)$ across all 38,958 orbit pairs:
  - $S(o, \text{mate } o) = 0$: **38,958 (100.0%)**.
  - Trace $\operatorname{tr}(S M) = \sum_o S(o, \text{mate } o) = 0$: **363 / 363 (100.0%)**.

### 2.3 100% Pass on All $k$-General Algebraic Identities
Every $k$-general identity verified symbolically was evaluated against all 363 controls:
- $M^2 = I$, $M = M^T$, $\operatorname{tr}(M) = 0$: 363 / 363 (100.0%).
- $M M_q = M_q M = M_q$, $[M, M_q] = 0$: 363 / 363 (100.0%).
- $G(o, \text{mate } o) = 0$ and $\operatorname{tr}(G M) = 0$: 363 / 363 (100.0%).
- $\operatorname{tr}_W(M) = 0$ on $W = \ker G$: 363 / 363 (100.0%).
- $(S^2)_{o, \text{mate } o} = -S(o, \text{mate } o)$ entrywise: 38,958 / 38,958 (100.0%).
- $\operatorname{tr}(S^2 M) + \operatorname{tr}(S M) = 0$: 363 / 363 (100.0%).
- $\operatorname{tr}(S^3 M) = (k-1) \operatorname{tr}(S M)$: 363 / 363 (100.0%).
- Anti-commutator identity $\operatorname{tr}(\{S, M\}^2) - \operatorname{tr}([S, M]^2) = 4 \operatorname{tr}(S^2)$: 363 / 363 (100.0%).
- Commutator identity $\operatorname{tr}(\{S, M\}^2) + \operatorname{tr}([S, M]^2) = 4 \operatorname{tr}((S M)^2)$: 363 / 363 (100.0%).

---

## 3. Algebraic Symmetries & Trace Identities

### 3.1 The Mate Involution $M$ and Gram Interactions
For an $\operatorname{srg}(4m^2, 2m, 1, 2)$ quotient system $(Q, S)$ with $n_o = 2\binom{m}{2} = m(m-1)$ orbits (for Conway $k=14, m=7$, $n_o = 42$), $M$ is the permutation matrix transposing each orbit $o$ with its mate orbit $\text{mate}(o) = o \oplus 1$:
1. **Involution Properties**: $M = M^T = M^{-1}$, $M^2 = I$, $\operatorname{tr}(M) = 0$. The spectrum on $\mathbb{R}^{n_o}$ is $+1$ with multiplicity $\binom{m}{2}$ and $-1$ with multiplicity $\binom{m}{2}$ (multiplicity 21 each for Conway).
2. **Gram Invariance $M M_q = M_q$**: The edge-incidence matrix $E$ satisfies $E(v, 2c) = E(v, 2c+1)$, so $E M = E$. Therefore:
   $$M_q M = (E^T E) M = E^T (E M) = E^T E = M_q, \quad M M_q = (E M)^T E = E^T E = M_q.$$
   Thus $[M, M_q] = 0$ and $(M - I)M_q = 0$. The column space of $M_q$ is contained in the $+1$ eigenspace of $M$.
3. **Vanishing of $G(o, \text{mate } o)$**: For an orbit $o$ with base edge-pair $\{i, j\}$ ($i < j$), coordinate functions satisfy $g_i(o) = 1, g_i(\text{mate } o) = 1$, while $g_j(o) = 1, g_j(\text{mate } o) = -1$, and $g_k(o) = 0$ for $k \notin \{i, j\}$. Thus:
   $$G(o, \text{mate } o) = \sum_{k=0}^{m-1} g_k(o) g_k(\text{mate } o) = (1)(1) + (1)(-1) = 0.$$
   Consequently, the diagonal of $G M$ vanishes identically, and $\operatorname{tr}(G M) = 0$.

### 3.2 Entrywise and Trace Identities for Powers of $S$ with $M$
1. **Entrywise Identity**: Equation $(S)$ is $(S^2)_{o, w} + S_{o, w} = (k-2)\delta_{ow} - G_{o, w}$. At $w = \text{mate}(o)$, since $o \ne \text{mate}(o)$ and $G(o, \text{mate}(o)) = 0$:
   $$(S^2)_{o, \text{mate } o} = -S(o, \text{mate } o) \quad \text{for every orbit } o.$$
2. **Second Power Trace**: Summing over all $o$:
   $$\operatorname{tr}(S^2 M) + \operatorname{tr}(S M) = 0.$$
3. **Third Power Trace**: Since $S g_i = 0$, $S G = 0$. Multiplying $(S)$ by $S$ yields $S^3 + S^2 = (k-2)S$. Multiplying by $M$ and taking the trace:
   $$\operatorname{tr}(S^3 M) + \operatorname{tr}(S^2 M) = (k-2) \operatorname{tr}(S M) \implies \operatorname{tr}(S^3 M) = (k-1) \operatorname{tr}(S M).$$
   - For Conway ($k=14$): $\operatorname{tr}(S^3 M) = 13 \operatorname{tr}(S M)$.
   - For controls ($k=22$): $\operatorname{tr}(S^3 M) = 21 \operatorname{tr}(S M)$.
4. **General Recurrence**: For $t_n = \operatorname{tr}(S^n M)$ ($n \ge 3$), $t_n + t_{n-1} = (k-2) t_{n-2}$. All traces $t_n$ are proportional to $\operatorname{tr}(S M)$. If $\operatorname{tr}(S M) = 0$, then $\operatorname{tr}(S^n M) = 0$ for all $n \ge 0$.

### 3.3 Connection to Row Kinds
Evaluating $S(o, \text{mate } o)$ across the four orbit row kinds:
- **Kind 2** ($Q(o, \text{mate } o) = 2$): Partner is mate. $S(o, \text{mate } o) = 0$.
- **Kind 1** ($Q(o, \text{mate } o) = 0, M_q = 1$): $S(o, \text{mate } o) = 0$.
- **Kind 0a** ($Q(o, \text{mate } o) = 0, M_q = 0$): $S(o, \text{mate } o) = 0$.
- **Kind 0b** ($Q(o, \text{mate } o) = 1, M_q = 0$): $S(o, \text{mate } o) \in \{-1, +1\}$.

Therefore: $S(o, \text{mate } o) \ne 0$ **if and only if** row $o$ is of kind 0b.
Under $K = \emptyset$, kind 2 is excluded, but kinds 1, 0a, and 0b remain. Thus:
$$\operatorname{tr}(S M) = 2 \sum_{c \in \text{kind 0b}} S(2c, 2c+1).$$
If kind 0b is absent in a hypothetical Conway residual, then $\operatorname{tr}(S M) = 0$ holds unconditionally.

---

## 4. Orthogonal Spectral Projectors & Krein / Ky Fan Bounds

### 4.1 Projectors of $S$ on $\mathbb{R}^{42}$
The sign matrix $S$ for $k=14$ satisfies $(S - 3I)(S + 4I) = -G$ with $S G = 0$, $\operatorname{tr}(S) = 0$, and $\operatorname{tr}(G) = 84$. The complete set of pairwise orthogonal projectors onto the eigenspaces of $S$ is:
$$E_0 = \frac{1}{12} G \quad (\text{rank } 7),$$
$$E_3 = \frac{1}{7}(S + 4I)(I - E_0) = \frac{4}{7} I + \frac{1}{7} S - \frac{1}{21} G \quad (\text{rank } 20),$$
$$E_{-4} = -\frac{1}{7}(S - 3I)(I - E_0) = \frac{3}{7} I - \frac{1}{7} S - \frac{1}{28} G \quad (\text{rank } 15).$$
They satisfy $E_0 + E_3 + E_{-4} = I_{42}$, $E_i E_j = \delta_{ij} E_i$, and $3 E_3 - 4 E_{-4} = S$.

### 4.2 Forensic Audit of $M$ Action on $U = \operatorname{span}(g_i)$
The coordinate vectors $g_i$ satisfy:
$$(M g_i)(o) = g_i(\text{mate } o) = \begin{cases} +g_i(o) & \text{if } i \text{ is the smaller edge of } o, \\ -g_i(o) & \text{if } i \text{ is the larger edge of } o, \\ 0 & \text{otherwise.} \end{cases}$$
The Gram inner product $(M g_i, g_j) = (12 - 4i) \delta_{ij}$. In the orthonormal basis $\hat{g}_i = g_i / \sqrt{12}$, the matrix $P_U M P_U$ is diagonal with eigenvalues:
$$\lambda_i(P_U M P_U) = 1 - \frac{i}{3} \in \left\{+1, +\frac{2}{3}, +\frac{1}{3}, 0, -\frac{1}{3}, -\frac{2}{3}, -1\right\}.$$
Because these eigenvalues are strictly anti-symmetric around 0:
$$\operatorname{tr}(M E_0) = \frac{1}{12} \operatorname{tr}(M G) = \sum_{i=0}^6 \left(1 - \frac{i}{3}\right) = 0 \quad (\text{Falsifying the heuristic claim } -7!).$$

### 4.3 Exact Trace Formulas for $E_3$ and $E_{-4}$
Since $M$ has zero diagonal, $\operatorname{tr}(M) = 0$. By linearity:
$$\operatorname{tr}(M) = \operatorname{tr}(M E_0) + \operatorname{tr}(M E_3) + \operatorname{tr}(M E_{-4}) = 0 + \operatorname{tr}(M E_3) + \operatorname{tr}(M E_{-4}) = 0.$$
Therefore:
$$\operatorname{tr}(M E_{-4}) = -\operatorname{tr}(M E_3) = -a, \quad \text{where } a = \operatorname{tr}(M E_3).$$
Evaluating $\operatorname{tr}(S M)$ via the spectral decomposition $S = 3 E_3 - 4 E_{-4}$:
$$\operatorname{tr}(S M) = 3 \operatorname{tr}(M E_3) - 4 \operatorname{tr}(M E_{-4}) = 3 a - 4(-a) = 7 a.$$
Thus:
$$a = \operatorname{tr}(M E_3) = \frac{1}{7} \operatorname{tr}(S M).$$
Since $\operatorname{tr}(S M) \in 2\mathbb{Z}$, $a$ is restricted to the lattice $\frac{2}{7}\mathbb{Z}$.

### 4.4 Krein and Ky Fan Operator Bounds
1. **Ky Fan Bound on $W = \ker G$**: The compression of $M$ to $W = \ker G$ ($\dim 35$), $M_W = P_W M P_W$, has spectrum:
   $\pm 1$ (multiplicity 15 each), $\pm 2/3$ (multiplicity 1 each), $\pm 1/3$ (multiplicity 1 each), and $0$ (multiplicity 1).
   By Ky Fan's maximum principle, the trace of any rank-20 orthogonal projector $E_3 \le P_W$ against $M_W$ is bounded by the sum of the 20 largest (or smallest) eigenvalues of $M_W$:
   $$\max \operatorname{tr}(M E_3) = 15 \times (+1) + \frac{2}{3} + \frac{1}{3} + 0 - \frac{1}{3} - \frac{2}{3} = 15.$$
   Thus $|a| \le 15$, giving unconstrained operator bounds:
   $$-15 \le a \le 15 \implies -105 \le \operatorname{tr}(S M) \le 105.$$
2. **Combinatorial Bound under $K = \emptyset$**: If $p_{0b}$ is the number of mate-pairs of kind 0b ($n_{0b} = 2 p_{0b} \le 42$):
   $$|\operatorname{tr}(S M)| \le 2 p_{0b} \le 42 \implies |a| \le \frac{2 p_{0b}}{7} \le 6.$$
3. **Integrality**: $a \in \mathbb{Z} \iff 14 \mid \operatorname{tr}(S M)$. When $a$ is an integer, it is an even integer $a \in \{-6, -4, -2, 0, 2, 4, 6\}$. A non-zero integer $a = \pm 2$ requires $|\operatorname{tr}(S M)| = 14$, which necessitates at least 7 mate-pairs of kind 0b ($p_{0b} \ge 7$, 14 orbits) with unanimous orientation.

---

## 5. Modular Restrictions Modulo 7, 2, 3

### 5.1 Modulo 7: Order-2 Nilpotency on $W = \ker G$
1. **Nilpotency**: Equation $(S)$ is $S^2 + S = 12 I - G$. Factoring:
   $$(S - 3I)(S + 4I) = -G.$$
   Modulo 7, $4 \equiv -3 \pmod 7$, so:
   $$(S - 3I)^2 \equiv -G \pmod 7.$$
   Let $N_7 = S - 3I$. On $W = \ker G$ ($\dim 35$), $G v = 0$, so:
   $$N_7^2 v = (S - 3I)^2 v \equiv 0 \pmod 7 \quad \text{for all } v \in W.$$
2. **Rank and Kernel Bounds**: For any linear map $T$ on a vector space $V$ over $\mathbb{F}_7$ with $T^2 = 0$, $\operatorname{im}(T) \subseteq \ker(T)$, forcing $\operatorname{rank}(T) \le \lfloor \dim(V)/2 \rfloor$. Since $\dim(W) = 35$:
   $$\operatorname{rank}_{\mathbb{F}_7}(N_7|_W) \le 17.$$
   On $\operatorname{im}(G)$ ($\dim 7$), $S = 0$, so $N_7 = -3I \equiv 4I$ is invertible of rank 7. Thus:
   $$7 \le \operatorname{rank}_{\mathbb{F}_7}(N_7) \le 24, \quad \dim \ker_{\mathbb{F}_7}(N_7) \ge 18.$$
3. **Discriminant-Prime Duality**:
   The roots of $x^2 + x - (k-2) = 0$ coalesce modulo $p$ if and only if $p \mid (2r+1) = \sqrt{4k-7}$.
   - For Conway ($k=14$): $4(14) - 7 = 49 = 7^2$. The unique discriminant prime is $p = 7$.
   - For controls ($k=22$): $4(22) - 7 = 81 = 3^4$. The unique discriminant prime is $p = 3$.
   This duality explains why $N_7^2 \equiv 0 \pmod 7$ on $W$ is unique to $k=14$. On $k=22$, $S$ is diagonalizable modulo 7, while nilpotency on $W$ occurs at $p = 3$.
4. **Subspace Non-Invariance**: $(G M W) \not\equiv 0 \pmod 7$. The subspace $W = \ker G$ is **not invariant** under $M$ modulo 7 or over $\mathbb{R}$.

### 5.2 Modulo 2: Unification of $(S)$ and $(U)$
- Since $S_{o, w} \in \{-1, 0, 1\}$, $S \equiv B \pmod 2$.
- Since $g_{i, o} \in \{-1, 0, 1\}$, $g \equiv E \pmod 2$, so $G \equiv M_q \pmod 2$.
- Modulo 2 reductions:
  $$(S) \pmod 2: \quad S^2 + S = 12 I - G \implies B^2 + B \equiv M_q \pmod 2.$$
  $$(U) \pmod 2: \quad Q^2 + Q + M_q = 12 I + 4 J \implies B^2 + B \equiv M_q \pmod 2.$$
  The $(S)$ and $(U)$ matrix equations modulo 2 are **identical**.
- The rank of $M_q$ over $\mathbb{F}_2$ is $m - 1$ for all $m \ge 3$ (for Conway, $\operatorname{rank}_{\mathbb{F}_2}(M_q) = 6$). This forces $\operatorname{rank}_{\mathbb{F}_2}(B) \ge 6$ and $\operatorname{rank}_{\mathbb{F}_2}(B + I) \ge 6$.

### 5.3 Modulo 3: Semisimplicity and Rank 15
- In Conway ($m=7, k=14$): $12 \equiv 0 \pmod 3$, so $S(S+I) \equiv -G \pmod 3$.
- Since $G^2 = 12 G \equiv 0 \pmod 3$, $G$ is nilpotent of order 2.
- On $W = \ker G$, $G = 0$, so $S(S+I) \equiv 0 \pmod 3$.
- Because $x(x+1)$ is squarefree in $\mathbb{F}_3[x]$, $S|_W$ is **semisimple (diagonalizable)** over $\mathbb{F}_3$ with eigenvalues in $\{0, 2\}$.
- The multiplicities are: eigenvalue 0 has dimension 27 (20 on $W$, 7 on $\operatorname{im}(G)$); eigenvalue 2 has dimension 15 on $W$.
- Exact modular ranks: $\operatorname{rank}_{\mathbb{F}_3}(S) = 15$, $\dim \ker_{\mathbb{F}_3}(S) = 27$.

---

## 6. Lean 4 Formalization

The formalization is located in `Conway/Z2KEmptyAlgebraic.lean` in the target worktree.

### 6.1 Theorem Statements
```lean
namespace Matrix99.Z2KEmptyAlgebraic

open ConwayOrbit Z2Quotient Z2TwinQuotient Z2QuotientMate

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

theorem S_sq_mate (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => S o w * S w (mate o)) = -S o (mate o)

theorem S_mate_range (h : QuotientSystem Q S) (o : Fin 42) :
    S o (mate o) = -1 ∨ S o (mate o) = 0 ∨ S o (mate o) = 1

theorem S_mate_zero_of_ne_one (h : QuotientSystem Q S) (o : Fin 42) (h1 : Q o (mate o) ≠ 1) :
    S o (mate o) = 0

theorem S_sq_mate_zero_of_ne_one (h : QuotientSystem Q S) (o : Fin 42) (h1 : Q o (mate o) ≠ 1) :
    sumI (fun w => S o w * S w (mate o)) = 0

theorem kempty_mate_range (h : QuotientSystem Q S) (hk : ∀ o, Q o (mate o) ≤ 1) (o : Fin 42) :
    S o (mate o) = -1 ∨ S o (mate o) = 0 ∨ S o (mate o) = 1

theorem kempty_sq_mate_eq_zero_of_zero (h : QuotientSystem Q S) (o : Fin 42) (hz : Q o (mate o) = 0) :
    sumI (fun w => S o w * S w (mate o)) = 0
```

### 6.2 Kernel and Axiom Audit
- Command: `lake env lean -M2048 -j1 Conway/Z2KEmptyAlgebraic.lean`
- Output:
  ```
  'Matrix99.Z2KEmptyAlgebraic.S_sq_mate' depends on axioms: [propext, Quot.sound]
  'Matrix99.Z2KEmptyAlgebraic.S_mate_range' depends on axioms: [propext, Quot.sound]
  'Matrix99.Z2KEmptyAlgebraic.S_mate_zero_of_ne_one' depends on axioms: [propext, Quot.sound]
  'Matrix99.Z2KEmptyAlgebraic.S_sq_mate_zero_of_ne_one' depends on axioms: [propext, Quot.sound]
  'Matrix99.Z2KEmptyAlgebraic.kempty_mate_range' depends on axioms: [propext, Quot.sound]
  'Matrix99.Z2KEmptyAlgebraic.kempty_sq_mate_eq_zero_of_zero' depends on axioms: [propext, Quot.sound]
  ```
- Axioms: strictly a subset of standard choice-free foundations `[propext, Quot.sound]`.
- Status: **PROVED (choice-free)**. Zero `sorry`, zero `sorryAx`, zero `Classical.choice`. Memory footprint verified < 2048 MiB.

---

## 7. Exact Reproduction Commands

All commands below are executable from `.worktrees/hz2-cubes` and terminate with 0 errors.

```bash
cd "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"

# 1. Lean 4 compilation and axiom check (PROVED choice-free)
lake build Conway.Z2KEmptyAlgebraic
lake env lean -M2048 -j1 Conway/Z2KEmptyAlgebraic.lean

# 2. Pytest suite covering all harness and probe modules (19 passed in ~12s)
python3 -m pytest tests/test_kempty_harness.py \
                   tests/test_projector_bounds_probe.py \
                   tests/test_trace_commutator_probe.py \
                   tests/test_mod7_probe.py -v

# 3. Fast baseline harness screening across all 363 controls (< 0.3s)
python3 -I scripts/z2_kempty_algebra/harness.py

# 4. Standalone trace and commutator probe (100% k-general pass)
python3 -I scripts/z2_kempty_algebra/trace_commutator_probe.py

# 5. Standalone spectral projector and Krein / Ky Fan bounds probe
python3 -I scripts/z2_kempty_algebra/projector_bounds_probe.py

# 6. Standalone modular algebra probe (mod 7 nilpotency, mod 2, mod 3)
python3 -I scripts/z2_kempty_algebra/mod7_probe.py
```
