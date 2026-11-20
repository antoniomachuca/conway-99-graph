# Note 50: Audit of Candidate Second-Order Identities for Closing hZ2 (Lead C and Lead D)

No candidate second-order identity in Lead C or Lead D passed §4.

**Date**: 2026-11-02  
**Author**: teamwork_worker_m1_14  
**Worktree**: `.worktrees/hz2-cubes` (branch `feat/hz2-cube-and-conquer`)  
**Status of hZ2**: **PENDING**  
**Status of Sparse Types r00–r07**: **PENDING** (none refuted)  
**Lean Formalization**: **None written** (per §4 and §5, Lean is blocked because no candidate passes §4)

---

## 1. Candidate Second-Order Identities Investigated

Following Prompt 39 and `ORIGINAL_REQUEST.md` (R3), candidate second-order identities were formulated and evaluated in the two untried directions:

### 1.1 Candidate 1 (Lead D): Exact Cover and Trace Contraction
Let $L = \{a, u, u'\}$ be an anchor line through the involution fixed point $a$ (with $u = 2e, u' = 2e+1$).
- $N(L)$ consists of $3(2m - 2)$ vertices:
  1. Points $z \in N(a) \setminus \{u, u'\}$ (size $2m - 2$);
  2. Far vertices $\{u, z\}$ meeting $u$ (size $2m - 2$);
  3. Far vertices $\{u', z\}$ meeting $u'$ (size $2m - 2$).
- $A_N$ is the induced cubic adjacency on $N(L)$ of size $3(2m - 2) \times 3(2m - 2)$.
- $W$ is the set of $2(m - 1)(m - 2)$ far vertices avoiding both $u$ and $u'$ ($|W| = 60$ at $k = 14$, $|W| = 180$ at $k = 22$).
- $C$ is the $W \times N(L)$ bipartite incidence matrix.
- $A_W$ is the induced adjacency matrix on $W$.

The fundamental exact cover condition is:
$$A_W C = R := 2J - C(I + A_N)$$
Candidate contracted identity:
$$\operatorname{Tr}(R R^T) = \operatorname{Tr}(R^T R)$$
Expanding via $R = 2J - C(I + A_N)$:
$$\operatorname{Tr}(R^T R) = 4 \operatorname{Tr}(J^T J) - 4 \operatorname{Tr}(J^T C(I + A_N)) + \operatorname{Tr}\left((I + A_N)^T C^T C (I + A_N)\right)$$

### 1.2 Candidate 2 (Lead C): Directed Twin Arc Asymmetry
For distinct lines $e, s \in \{0, \dots, m - 1\}$ through $a$:
- Arc $e \to s$: $a(e, s) = 1 \iff \mu_{2e}$ acts as the twin map on edge $E_s = \{2s, 2s + 1\}$.
- Reverse arc $s \to e$: $a(s, e) = 1 \iff \mu_{2s}$ acts as the twin map on edge $E_e = \{2e, 2e + 1\}$.
- Kind 2 of $\{e, s\}$ is $a(e, s) = 1$ and $a(s, e) = 1$.
- Non-kind-2 pairs $\{e, s\} \notin K$ partition into:
  - Type A (at $e$): $a(e, s) = 1, a(s, e) = 0$ (unidirectional arc $e \to s$);
  - Type B (at $e$): $a(e, s) = 0, a(s, e) = 1$ (unidirectional arc $s \to e$);
  - Type Z (at $e$): $a(e, s) = 0, a(s, e) = 0$ (no twin arc).
- Candidate identity: Asymmetry sum $a(e, s) - a(s, e)$ or local out/in degree deficit $d_{\mathrm{out}}(e) - d_{\mathrm{in}}(e) = n_A(e) - n_B(e)$.

### 1.3 Candidate 3 (Lead C): Partner Orbit Transitions on Line Pairs
By `Z2Partner.partner`, the partner map $\pi: \mathcal{O}_W \to \mathcal{O}_W$ is a fixed-point-free involution on the orbits of far vertices:
- For $m = 7$, there are 42 orbits distributed as 2 orbits on each of the $\binom{7}{2} = 21$ line pairs.
- For $m = 11$, there are 110 orbits distributed as 2 orbits on each of the $\binom{11}{2} = 55$ line pairs.
- If $\{e, s\} \in K$, its 2 orbits map to each other under $\pi$ (internal loop).
- If $\{e, s\} \notin K$, its orbits map to orbits on other line pairs $\{e', s'\} \ne \{e, s\}$.
- Let $P$ be the $\binom{m}{2} \times \binom{m}{2}$ line-pair partner transition matrix. Candidate conservation identity:
$$\operatorname{Tr}(P) = 4|K|$$

### 1.4 Candidate 4 (Lead C): Quadratic Adjacency on $W$
For distinct vertices $u \ne v \in W$, strongly regular graph parameters impose:
$$(A_W^2)_{u, v} + A_W(u, v) = 2 - (C C^T)_{u, v}$$
Candidate contracted identity:
$$\sum_{u \ne v} \left[(A_W^2)_{u, v} + A_W(u, v) + (C C^T)_{u, v}\right] = 2 |W| (|W| - 1)$$

---

## 2. Linearity Analysis (Filter 1)

Prompt 39 Filter 1 requires showing whether a candidate identity is a linear combination of Note 22 one-point rows. If it is, execution stops immediately with **Status: no argument**.

### 2.1 Candidate 1 (Lead D): Linearity Verdict
In Candidate 1, expanding $\operatorname{Tr}(R^T R)$:
$$\operatorname{Tr}(R^T R) = 4 \operatorname{Tr}(J^T J) - 4 \operatorname{Tr}(J^T C(I + A_N)) + \operatorname{Tr}\left((I + A_N)^T C^T C (I + A_N)\right)$$
- $J$ is the $|W| \times 3(2m - 2)$ matrix of all ones. $\operatorname{Tr}(J^T J) = |W| \cdot 3(2m - 2)$.
- The column sums of $C$ are constant: each column $y \in N(L)$ has exactly $k - 4 = 2(m - 2)$ incident vertices in $W$.
- Therefore, $J^T C$ is a constant matrix with all entries equal to $2(m - 2)$.
- The term $\operatorname{Tr}\left((I + A_N)^T C^T C (I + A_N)\right)$ depends on the graph only through $C^T C$ and $A_N$.
- By Note 22 §3.2, $C^T C$ (point-pair coincidence counts over $W$) is completely fixed to constants by Step A, Step B, B', and C4 of Notes 16 and 19.
- In `scripts/z2_q0_global/global_anchor.py` mode `lc`, adding the exact-cover letter-class rows added **rank 0 over $\mathbb{Q}$** (219/219) and **rank 0 over GF(2)** (210/210).
- In our test script `scripts/z2_second_order/test_lead_d_exact_cover.py`, double evaluation verified that $\operatorname{Tr}(C^T C) = 1080$ identically across all tested controls.

**Filter 1 Verdict for Candidate 1**: In the span of Note 22 one-point rows.  
$$\textbf{Status: no argument. Stop.}$$

### 2.2 Candidate 4 (Lead C Quadratic Adjacency): Linearity Verdict
In Candidate 4, contracting the quadratic relation over all pairs $u \ne v \in W$:
$$\sum_{u \ne v} (A_W^2)_{u, v} = \mathbf{1}^T A_W^2 \mathbf{1} - \operatorname{Tr}(A_W^2) = |W| (k - 6)^2 - |W| (k - 6)$$
$$\sum_{u \ne v} A_W(u, v) = |W| (k - 6)$$
$$\sum_{u \ne v} (C C^T)_{u, v} = \mathbf{1}^T C C^T \mathbf{1} - \operatorname{Tr}(C C^T) = \sum_{y \in N(L)} (\text{col\_sum}(y))^2 - \operatorname{Tr}(C^T C)$$
Every single term on both sides evaluates to a known scalar polynomial in $(v, k, \lambda, \mu)$, identically matching $2 |W| (|W| - 1)$. The contraction adds 0 rank over the standard SRG degree equations and one-point rows.

**Filter 1 Verdict for Candidate 4**: In the span of Note 22 one-point rows.  
$$\textbf{Status: no argument. Stop.}$$

---

## 3. Double-Evaluated Control Computations (Filter 2)

Prompt 39 Filter 2 requires testing candidates on non-kind-2 line pairs of $\Gamma_3$ ($|K| = 23$) and $\Gamma_4$ ($|K| = 31$). Every count must be computed twice (by two independent enumeration orders or formula vs enumeration). If the identity holds on non-kind-2 pairs without a factor $(k - 14)$, it does not use $k = 14$ and stops with **Status: no argument**.

### 3.1 Verification Setup on Controls
- Control cache: `~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl` (363 involution records across 5 graphs).
- Non-kind-2 line pairs available:
  - BvLS ($srg(243, 22, 1, 2)$): $|K| = 55$ (0 non-kind-2 pairs; complete on 11 lines).
  - $\Gamma'$ ($srg(243, 22, 1, 2)$): $|K| = 55$ (0 non-kind-2 pairs; complete on 11 lines).
  - $\Gamma_3$ ($srg(243, 22, 1, 2)$): $|K| = 23$ (**32 non-kind-2 pairs**).
  - $\Gamma_4$ ($srg(243, 22, 1, 2)$): $|K| = 31$ (**24 non-kind-2 pairs**).
  - Paley(9) ($srg(9, 4, 1, 2)$): $|K| = 1$ (0 non-kind-2 pairs; complete on 2 lines).

### 3.2 Double Evaluation of Candidate 2 (Directed Twin Arcs)
Candidate 2 was tested across all 363 involution records in `q0_ctl.pkl` using `scripts/z2_second_order/test_lead_c_arcs.py`:
- **Method 1**: Star permutation lookup $\mu_{2e}(2s) == 2s + 1$.
- **Method 2**: Far-vertex adjacency check $X[\operatorname{far}(2e, 2s), \operatorname{far}(2e, 2s+1)] == 1$ and $X[\operatorname{far}(2e+1, 2s), \operatorname{far}(2e+1, 2s+1)] == 1$.
- **Disagreement count**: **0** across all 363 records.

**Observed Data**:
```text
Graph      Records   m   |K|   non-K pairs   Asymmetric pairs (a(e,s) != a(s,e))   Total n_A
----------------------------------------------------------------------------------------
BvLS           243  11    55             0                                     0           0
Gamma'           3  11    55             0                                     0           0
Gamma3          27  11    23            32                                     0           0
Gamma4          81  11    31            24                                     0           0
Paley9           9   2     1             0                                     0           0
```

**Key Discovery**:
Across all 27 involutions of $\Gamma_3$ (864 non-kind-2 pair evaluations) and all 81 involutions of $\Gamma_4$ (1,944 non-kind-2 pair evaluations):
$$a(e, s) = a(s, e) \quad \text{identically for all } e, s.$$
Asymmetric pairs (Types A and B) **never occur**: $n_A(e) = n_B(e) = 0$ identically for every line $e$.
Every pair of lines is either:
- **Kind 2**: $a(e, s) = a(s, e) = 1$; or
- **Type Z**: $a(e, s) = a(s, e) = 0$.

Therefore, the asymmetry identity $a(e, s) - a(s, e) = 0$ and the local deficit $d_{\mathrm{out}}(e) - d_{\mathrm{in}}(e) = 0$ hold identically on all control graphs with **no factor of $(k - 14)$**.

**Filter 2 Verdict for Candidate 2**: Holds on non-kind-2 pairs without a factor $(k - 14)$.  
$$\textbf{Status: no argument. Stop.}$$

---

## 4. The $(k - 14)$ Factor Analysis (Filter 3)

Prompt 39 Filter 3 requires that any surviving candidate identity must be impossible for at least one of r00–r07 at $k = 14$, while the same formal expression is possible for a non-edge of $K$ at $k = 22$, with the difference carried by $(k - 14)$ or an equivalent count zero only at $k = 14$.

### 4.1 Candidate 3 (Partner Orbit Transitions): Factor Analysis
In `scripts/z2_second_order/test_lead_c_partners.py`, the partner involution $\pi$ was evaluated twice:
- **Method 1**: Full graph neighborhood intersection $N(w) \cap N(tw)$.
- **Method 2**: Binary adjacency intersection $X[w, :] \cap X[tw, :]$.
- **Disagreement count**: **0** across all records.

**Observed Control Behavior**:
- $\operatorname{Tr}(P) = 4|K|$ identically on all graphs.
- For non-kind-2 pairs $\{e, s\} \notin K$, internal partner self-loops are 0 identically.
- On $\Gamma_3$ ($|K| = 23$): of the 128 non-kind-2 far vertices, 64 transition to share-1 line pairs and 64 transition to disjoint line pairs.
- On $\Gamma_4$ ($|K| = 31$): of the 96 non-kind-2 far vertices, 96 transition to share-1 line pairs and 0 transition to disjoint line pairs.

### 4.2 Application to an Isolated Line at $k = 14$
Consider an isolated line $L_0$ in $K$ ($\kappa_0 = \operatorname{deg}_K(L_0) = 0$):
- At $k = 14$ ($m = 7$), all 6 line pairs containing $L_0$ are non-edges of $K$.
- These 6 line pairs contain $6 \times 2 = 12$ orbits of far vertices.
- By `Z2PartnerStructure.pairAt_no_reuse` (PROVED choice-free), $\pi$ is a 1-factor on the 42 orbits.
- The 12 orbits on $L_0$ must pair with 12 distinct orbits.
- Can they pair with the 30 orbits supported on the remaining $\binom{6}{2} = 15$ line pairs avoiding $L_0$?
  - Number of available target orbits: 30.
  - Number of outgoing partner arcs from $L_0$: 12.
  - Since $12 \le 30$ and $12$ is even (6 pairs), there is **no pigeonhole violation** and **no parity contradiction**.
- The equation $\operatorname{Tr}(P) = 4|K|$ yields $\operatorname{Tr}(P) = 0$ when $|K| = 0$ (r00), which is completely consistent with all 42 orbits being cross-pair partners.
- The partner count contains no algebraic factor $(k - 14)$ that vanishes or forces an impossible denominator at $k = 14$.

**Filter 3 Verdict for Candidate 3**: No $(k - 14)$ factor forbids an isolated line.  
$$\textbf{Fails Test 3.}$$

---

## 5. Type-by-Type Scope Assessment Across Types r00–r07

Prompt 39 §4 and §7 require a type-by-type assessment of the eight sparse types r00–r07.
- By Theorem P′ (`Z2Q0Deg3.noKDeg3`, PROVED choice-free), $\Delta(K) \le 2$.
- The 21 dense types r08–r28 ($|K| \ge 4$) are all PROVED at CNF scope (Note 31).
- The 8 sparse types r00–r07 ($|K| \le 3$) all possess at least one isolated vertex (K-degree 0).

Since no candidate second-order identity passed the 4-filter pipeline, none of the eight types r00–r07 is refuted by these leads:

| Type | $|K|$ | $K$-Structure | Isolated Vertices | Status | Evidence / Script & Log |
|---|---|---|---|---|---|
| **r00** | 0 | $\emptyset$ (7 isolated vertices) | 7 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r01** | 1 | $P_2$ (1 edge, 5 isolated) | 5 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r02** | 2 | $P_3$ (path of 2 edges, 4 isolated) | 4 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r03** | 2 | $2P_2$ (2 disjoint edges, 3 isolated) | 3 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r04** | 3 | $C_3$ (triangle, 4 isolated) | 4 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r05** | 3 | $P_4$ (path of 3 edges, 3 isolated) | 3 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r06** | 3 | $P_2 + P_3$ (edge + 2-path, 2 isolated) | 2 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |
| **r07** | 3 | $3P_2$ (3 disjoint edges, 1 isolated) | 1 | **PENDING** | Survives; `audit_second_order.py`, `audit_second_order.log` |

**Taxonomic Classification Note**:
Per `AGENTS.md` §2:
- The sparse types r00–r07 are classified as **PENDING** (open mathematical hypotheses). In earlier SAT triage (Note 31), they timed out without a certificate (EXPLORED). In the present second-order identity audit, they remain unrefuted.
- Because types r00–r07 all survive, the mathematical hypothesis hZ2 remains strictly **PENDING**.

---

## 6. Epistemic Guardrails and Lean Status

1. **Epistemic Guardrails**:
   - In adherence to `AGENTS.md` and `prompt_39_second_order.md`, no SAT solvers were run, no remote SSH/omarchy commands executed, and no git commits made.
   - All Python scripts were executed via `python3 -I` through `scripts/z2_q0_parity/run_child.py` (nice 19, kill at 280 s).
   - Every count on control graphs was evaluated twice, with 0 disagreements observed.
2. **Lean Formalization Statement**:
   - Per Prompt 39 §5 and `ORIGINAL_REQUEST.md` R4:
     > *"Lean formalization: Permitted ONLY if §4 passes for all eight types r00–r07 with 0 sorry and standard axioms. If no candidate passes, state so explicitly in Note 50 and write NO Lean file."*
   - Because no candidate second-order identity passed §4, **no Lean file was written or modified**.

---

## 7. Supporting Verification Scripts and Logs

All verification scripts and outputs supporting this note are preserved in the repository:
- `scripts/z2_second_order/test_lead_d_exact_cover.py` (log: `~/conway_scratch/second_order_20261102/test_lead_d_exact_cover.log`)
- `scripts/z2_second_order/test_lead_c_arcs.py` (log: `~/conway_scratch/second_order_20261102/test_lead_c_arcs.log`)
- `scripts/z2_second_order/test_lead_c_partners.py` (log: `~/conway_scratch/second_order_20261102/test_lead_c_partners.log`)
- `scripts/z2_second_order/test_lead_c_quadratic.py` (log: `~/conway_scratch/second_order_20261102/test_lead_c_quadratic.log`)
- `scripts/z2_second_order/audit_second_order.py` (log: `~/conway_scratch/second_order_20261102/audit_second_order.log`)
