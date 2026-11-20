# Path 45. Design, Prototyping, and Sizing of a Custom Search for Open K-Types of hZ2

Date: 2026-11-01. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).  
Scratch directory, left intact: `~/conway_scratch/custom_search_20261101/`.  
Code delivered: `scripts/z2_custom_search/` in `.worktrees/hz2-cubes`; the project-root copy predates the audit fixes and is not synchronized.  
Status taxonomy: **EXPLORED** (algorithmic prototype, Knuth random-walk sizing, and empirical benchmarks; Lean kernel foundations unimpacted). Lean results quoted below as **PROVED (choice-free)** have `#print axioms` a subset of `[propext, Quot.sound]`, as recorded in the cited module.

---

## 1. Short Answer

Standalone custom search for the open K-types ($r00$–$r07$) of the involution elimination hypothesis $hZ2$ in Conway's 99-graph problem is not feasible under this prototype architecture.

A C++17 custom search prototype (`scripts/z2_custom_search/`) implementing orderly row-by-row generation of the 42-orbit Even Quotient matrix $Q \in \{0, 1, 2\}^{42 \times 42}$ with quadratic distance-2 regular graph cuts $(U)$, linear block capacity cuts $(Ue)$, kind-2 partner assignments, and dynamic canonical augmentation under $G_r = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_7}(K)$ was evaluated. Canonical augmentation is built only for the built-in $m=7$ types; the $\Gamma_3/\Gamma_4$ controls are loaded from JSON without $G_r$, so those runs exercise pruning and completion, not canonicity (see §4.1).
1. **Control Evaluation**:
   - Prefix pruning was verified row-by-row on the compiled C++ binary `z2_search` in `scripts/z2_custom_search/test_controls.py` on the known quotients of strongly regular graphs $\Gamma_3$ (27 involutions) and $\Gamma_4$ (81 involutions) with parameters $\operatorname{srg}(243, 22, 1, 2)$ at $m=11$. All 27 $\Gamma_3$ quotients and all 81 $\Gamma_4$ quotients passed prefix pruning across all 110 rows. Following the remediation of an over-pruning defect at `search_core.cpp:751` in the row-candidate suffix checks, prefix completions for $k=40$ (0.0013 s, 71 nodes), $k=30$ (0.0488 s, 81 nodes), and $k=20$ (0.1847 s, 91 nodes) all completed to certified quotients matching ground truth with 0 discrepancies and 0 errors under `check_system`, while completions for $k=10$ (300 s cap) and $k=0$ (from scratch, 60 s cap) timed out. The `--mode check` path also calls `is_canonical`, but the JSON loader leaves $G_r$ empty, so that call returns true for every row; the canonicity requirement is not met (see §4.1).
   - Deterministic DFS runs on certified unsatisfiable configurations $r19$ ($P_5 + P_2$), $r18$ ($P_6$), and maximum K-degree 3 ($kdeg3$) timed out at 300 s without establishing unsatisfiability. A two-row fixed-prefix run on $kdeg3$ also timed out, at 1800 s (9,744,005 nodes, depth 15), while the same prefix on $r02$ timed out at 60 s. In plain words, no negative control passed.
2. **Top-Level Combinatorial Explosion on Open Type $r02$ ($P_3$, $|G_2|=6,144$)**:
   - Exact enumeration at top levels reveals an explosive branching profile: Depth 0 (Root) = 1 node; Depth 1 (Row 0) = 25 nodes; Depth 2 (Row 1) = 25 nodes ($b_1 = 1.00$, partner fixed in $K=\{0, 6\}$); Depth 3 (Row 2) = **12,555,332 exact candidate prefixes** ($b_2 = 502,213.28$ candidate rows per prefix).
   - Engine throughput was benchmarked at **22,595.8 nodes/second** on an Apple Silicon Mac under `nice -n 10`.
3. **Search Tree Sizing via Knuth Random-Walk Probes**:
   - An 80-sample statistical probe across three independent random seeds and sample sizes yielded a combined mean search tree size of **$3.01 \times 10^{23}$ nodes** (median: **$1.31 \times 10^{23}$ nodes**).
   - 100% of sampled walks terminated at dead ends by depth 11 (98.8% by depth 9).
   - At the measured engine throughput, traversing this tree requires an estimated **$3.70 \times 10^{15}$ CPU-hours** (mean) and **$1.61 \times 10^{15}$ CPU-hours** (median).
4. **Reference to Note 44 (Plain CDCL Cube-and-Conquer)**:
   - In Note 44 (`44_cost_estimate.md`), Knuth random probes using CaDiCaL 2.1.3 on the Lean-bridged CNF for $r02$ yielded a leaf median of 137 h and a leaf mean of $4.99 \times 10^5$ h (90% bootstrap interval: $2.4 \times 10^4$ to $1.13 \times 10^6$ h), with Note 44 explicitly emphasizing that the confidence interval spans most of the mean and that neither figure constitutes a budget.
5. **Operational Feasibility and Pivot**:
   - Sizing shortfalls on available compute exceed feasible limits on local Mac, omarchy (11,520 CPU-hours), and supercomputing allocations.
   - Row-by-row orderly generation on the even quotient matrix with prefix checks of $(U)$ and $(Ue)$, without lookahead or incremental sign completion $(S)$, is not feasible for open type $r02$ due to an estimated search tree size of order $10^{23}$ nodes. This assessment applies strictly to the current prototype implementation.
   - If custom search techniques are considered in the future, they could at most serve as a shallow lookahead cuber ($d \le 2$) against existing Lean-bridged CNFs, delegating refutations to CDCL SAT solvers with DRAT certification.

---

## 2. Design Comparison of Candidate Representations

Three primary representations for a custom search were evaluated during Phase 0 and Milestones 1–3:
1. Candidate 1: Stars at $N(a)$ with Precomputed Cross-Link Tables.
2. Candidate 2: 42-Orbit Quotient Matrices $(Q, S)$ under $G_r$.
3. Candidate 3: Direct Residual Graph $X$ Encoding.

### 2.1 Candidate 1: Stars at $N(a)$ with Precomputed Cross-Link Tables

- **Search Object**: Matchings $(\mu_u, \nu_u)$ on the 12 non-neighbor vertices of $N(a)$ for each of the 14 vertices $u \in N(a)$.
- **Candidate Counts per Step**:
  - At K-degree 1 ($n_{\text{free}} = 5$): $(9!!)^2 = 893,025$ matching pairs; 824,064 admissible connected pairs, partitioning into 318 classes under stabilizer $2^5 \cdot 5! = 3,840$ (Note 37 §7.3).
  - At K-degree 0 ($n_{\text{free}} = 6$): $(11!!)^2 = 108,056,025$ matching pairs; $> 10^7$ admissible pairs.
  - At K-degree 2 ($n_{\text{free}} = 4$): $(7!!)^2 = 11,025$ matching pairs.
- **Storage Bottleneck**: Deeper pairwise cross-link consistency requires checking whether edges between anchors form an exact 2-cover over the 60 far vertices $W$. Precomputing pairwise cross-link compatibility tables for $8.24 \times 10^5$ stars requires $(8.24 \times 10^5)^2 \text{ bits} \approx 85\text{ GB}$ per pair of anchors ($> 1.7\text{ TB}$ across all 21 anchor pairs), exceeding host RAM and scratch disk capacity.
- **Propagation Weakness**:
  - Parity consistency provides zero pruning: modulo 2, every drawn star is consistent. One anchor has rank 210; two anchors have rank 495–496; all seven anchors with all pairwise cross-links achieve rank 2,814–2,864 with **zero GF(2) contradictions** (Note 22 §1.1). Letter classes add rank 0 over $\mathbb{Q}$ and GF(2).
  - Continuous relaxations remain feasible with 240+ fractional variables. Integer linear programming (MILP via HiGHS) and pseudo-Boolean solving (RoundingSat) hit 30-minute timeouts without finding an integer point or refutation (Note 37, Note 43).
- **Verdict**: Disqualified due to candidate explosion, multi-terabyte cross-link storage, and complete absence of early linear/algebraic propagation.

### 2.2 Candidate 3: Direct Residual Graph $X$ Encoding

- **Search Object**: Symmetric adjacency matrix $X \in \{0, 1\}^{84 \times 84}$ of the 84-vertex residual graph, degree 12, with $\binom{84}{2} = 3,486$ variables (1,722 free variables after $t$-invariance).
- **Defining Constraints**: The strongly regular graph parameters $\lambda = 1$ and $\mu = 2$ require 2-hop intersection constraints:
  $$\sum_{w=0}^{83} X_{uw} X_{vw} = 1 \quad (\text{if } X_{uv} = 1), \qquad \sum_{w=0}^{83} X_{uw} X_{vw} = 2 \quad (\text{if } X_{uv} = 0).$$
- **Formula Bloat & Non-Locality**:
  - In propositional SAT encodings (`cnfZ2K r` and `cnfZ2KN r ss`), linearizing the products $X_{uw} X_{vw}$ introduces 963,144 auxiliary Tseitin variables and $\approx 1.91 \times 10^6$ clauses.
  - At shallow and intermediate search depths, partial neighborhoods have dot products 0 or 1. Unit propagation (BCP) is dormant until nearly all 12 neighbors of a vertex are assigned.
  - Solvers thrash branching on Tseitin auxiliaries without discovering global graph contradictions: 0 of 30 level-1 normal-form cases closed in 60 s; 0 of 21 $r02$ level-2 cases closed in 1 hour; 24-hour runs on $r02$ with CaDiCaL 2.1.3 and Kissat 4.0.4 spent 55–102 million conflicts without a verdict (Prompt 37).
- **Verdict**: Disqualified as a primary search engine. Direct search on $X$ inherits the non-locality and delayed propagation that stalls general CDCL solvers.

### 2.3 Candidate 2: 42-Orbit Quotient Matrices $(Q, S)$ under $G_r$

- **Search Object**: Symmetric matrix $Q \in \{0, 1, 2\}^{42 \times 42}$ with zero diagonal ($\binom{42}{2} = 861$ variables), representing the quotient of the 84 residual vertices under the 42 orbits of $t$.
- **Structural Properties**:
  - Degree & Partner: Each row has sum 12. Exactly one entry is 2 (the partner orbit), exactly ten entries are 1, and thirty entries are 0.
  - Linear Block Capacities $(Ue)$: The sum of entries meeting edge $v \in [0, 6]$ is fixed to $4 - 2 E(v, i)$ (sum = 4 on 5 external edges; sum = 2 on 2 base edges).
  - Monotonic Quadratic Target $(U)$: For any two rows $i \neq j$:
    $$\sum_{k=0}^{41} Q_{ik} Q_{jk} = 4 - M_q(i, j) - Q_{ij} \in \{0, 1, 2, 3, 4\}.$$
    Because all entries $Q_{ik} \ge 0$, the partial dot product $\sum_{k < col} Q_{ik} Q_{jk}$ is monotonically non-decreasing. Any prefix exceeding the target is pruned immediately.
  - Dynamic Symmetry Reduction: Canonical augmentation under the stabilizer $G_r = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_7}(K)$ ensures only lexicographically minimal row completions under the prefix-stabilizer are explored. This is active for the built-in $m=7$ types; the JSON-loaded $\Gamma_3/\Gamma_4$ controls carry no $G_r$ and run without this filter (§4.1).
- **Two-Level Hybrid Architecture**:
  - *Level 1*: Backtrack search for valid even quotient matrices $Q$ satisfying $(U)$, $(Ue)$, and kind-2 restrictions under $G_r$.
  - *Level 2 (Sign Completion)*: For any surviving matrix $Q$, test for a signing $S \in \{-1, 0, 1\}^{42 \times 42}$ satisfying $(S): S^2 + S = 12 I - G$ and $(So): S g_i = 0$.
- **Verdict**: Selected as the algorithmic core for the prototype. It operates on only 861 variables, enforces exact distance-2 graph properties directly, and reduces $r02$ to 25 canonical prefixes at depth 2. However, as demonstrated in Section 5, Level 1 alone exhibits a massive intermediate breadth balloon at depths 3–7.

### 2.4 Representation Trade-Off Matrix

| Feature / Dimension | Candidate 1: Stars at $N(a)$ | Candidate 2: Quotient $(Q, S)$ | Candidate 3: Direct Residual $X$ |
| :--- | :--- | :--- | :--- |
| **Search Space Objects** | 14 local star matchings | $42 \times 42$ matrix over $\{0, 1, 2\}$ | $84 \times 84$ adjacency matrix |
| **Primary Variable Count** | 824,064 to $> 10^7$ star options | **861 variables** ($\binom{42}{2}$) | 1,722 free variables (963k in CNF) |
| **Branching Candidates / Step** | $10^4$–$10^6$ matching pairs | 25 at $d=1$; 502,213 at $d=2$ | 2 ($0$ or $1$ per edge) |
| **Linear Propagation Strength** | Zero (GF(2) rank deficient; LP fractional) | **High** (exact block sums from $(Ue)$) | Very weak (dormant unit propagation) |
| **Non-Linear Pruning** | Infeasible multi-TB cross-link tables | **High** (monotonic $(U)$ dot products) | 2-hop products require full neighbor assignment |
| **Isomorph Rejection Cost** | Undefined across anchor classes | **Not measured** ($|G_r| = 645,120$ for $r00$, $6,144$ for $r02$ at $m=7$; JSON controls load no $G_r$) | Expensive graph isomorphism (nauty) |
| **Lean Bridge Availability** | None (requires formalizing star catalogs) | Bridge to $hZ2$ exists (`noInvolution_of_quotient`) | Bridge to $hZ2$ exists (`noInvolution_of_ktype_nf_mixed`) |
| **Selection Verdict** | **DISQUALIFIED** (memory & propagation) | **PROTOTYPED** (selected for M1–M3) | **DISQUALIFIED** (Tseitin bloat & thrashing) |

---

## 3. Certificate Route Formulation and DRAT Limits

A formal certificate mechanism must be specified before any search result can be incorporated into the mathematical status of $hZ2$. Three routes were evaluated in Survey 2 (`explorer_survey_custom_2`):

### 3.1 Option A: Domain-Lookahead Cubing against Existing Lean-Bridged CNFs

- **Mechanics**: The custom search operates as a domain-lookahead cuber. It generates a decision tree $T$ branching on variables corresponding to Boolean literals in existing Lean-bridged CNFs:
  - For open types $r01$–$r07$: The 260 level-2 Normal Form case CNFs `cnfZ2KN r ss` bridged by `Conway/Z2KTypeNFData.lean` (`noInvolution_of_ktype_nf_mixed`, **PROVED (choice-free) as an implication**).
  - For $r00$: The 12 subcases `cnfKE tailKE c` bridged by `Conway/Z2KTypeV2.lean` (`noInvolution_of_ktype_cnfs_v2`, **PROVED (choice-free) as an implication**).
  - For the full quotient relaxation: `cnfEvenQuotient` bridged by `Conway/Z2CnfQuotient.lean` (`noInvolution_of_quotient`, **PROVED (choice-free) as an implication**).
- Each leaf cube `CNF ++ units p` is refuted by a standard SAT solver (CaDiCaL 2.1.3 / Kissat 4.0.4) emitting a DRAT resolution proof.
- Proofs are certified by `drat-trim -t`, and the decision tree is closed in Lean via `ConwayCNF.unsat_of_cubes`.
- **Taxonomy Status**: **not run** (no lookahead cubing campaign was executed against `cnfZ2KN`).

### 3.2 Why Direct DRAT Certification of Custom Search Cuts Is Not Available

The reason a custom search engine cannot emit standalone DRAT proofs of its own domain cuts is structural:
1. **BCP Restriction of DRAT Checking**: Proof checkers (`drat-trim`) verify resolution lemmas via Reverse Unit Propagation (RUP) and Reverse Asymmetric Tautology (RAT). RUP checks that the negation of an added clause produces a conflict under **Boolean Constraint Propagation (BCP)** using existing clauses.
2. **Domain Cuts are Non-BCP**: The pruning power of a custom search arises from domain-specific mathematical deductions:
   - $(U)$ monotonic dot-product saturation;
   - $(Ue)$ block-sum capacity violations;
   - 51-row degree-parity cutting planes (Note 43);
   - Mod-4 arithmetic cuts;
   - Dynamic isomorph rejection under $G_r$.
   None of these deductions is a RUP or RAT step in the base CNF; a domain-cut clause written directly to a DRAT log would not be checked (`s NOT VERIFIED`). Translating domain cuts into low-level resolution steps requires an explicit proof-producing linear algebra or PB engine; no such engine was built here.
3. **Isomorph Rejection Cannot Be Certified by DRAT**: Canonical augmentation prunes branches that are isomorphic to previously explored branches under $G_r$. An isomorphic branch may contain satisfying assignments; it is pruned solely because an isomorphic copy exists elsewhere in the search space. Because the branch itself is **not unsatisfiable in the base CNF**, `drat-trim` cannot verify an isomorph-rejected branch without formal symmetry-breaking clauses being added to the CNF a priori.

### 3.3 Option B: Specifying a New Lean Bridge to hZ2 (Rejected)

- **Mechanics**: Formalize the custom search representation, orderly generation algorithm, and canonical augmentation theorem directly within Lean 4.
- **Why Option B is Rejected**:
  1. *Formalization Volume*: Requires 2,000–4,000 lines of advanced Lean 4 proofs formalizing group actions, stabilizer chains, and orderly generation completeness. Estimated timeline: 4 to 8 weeks of specialized mathematical engineering.
  2. *Kernel Memory Exhaustion*: The Lean 4.33.1 kernel requires approximately $4.7\text{ MB}$ of memory per leaf declaration in `decide +kernel`. Search trees exceeding $10^4$ nodes cannot be verified within the kernel without splitting into thousands of files, exhausting kernel memory limits.

### 3.4 Option C: Independent Second Implementation (Explored)

- **Mechanics**: Dual-track implementation of the custom search in C++ and Python, cross-checking intermediate branch counts, depth profiles, and solutions against positive and negative control suites.
- **Taxonomy Status**: Strictly **EXPLORED** under `AGENTS.md` and `GEMINI.md`.
- **Role**: Option C provides unconstrained execution speed for benchmarking and Knuth tree sizing. It was adopted for Milestones 1–3 to obtain empirical go/no-go data without proof-emission bottlenecks.

### 3.5 Certificate Route Comparison

| Route | Implementation Scope | Proof Tool | Lean Kernel Bridge | Final Taxonomy Status | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Option A** (Domain Cuber) | Custom cuber ($d \le 2$) + CDCL solver | `drat-trim -t` | Existing (`unsat_of_cubes`, `noInvolution_of_ktype_nf_mixed`) | **not run** | Viable pivot (not executed) |
| **Option B** (New Lean Bridge) | Custom search verified in Lean kernel | Lean 4.33.1 (`decide +kernel`) | New bridge (2,000–4,000 LOC needed) | **PENDING** | Rejected (4–8 wks, RAM cap) |
| **Option C** (Cross-Check) | Dual C++/Python engines + control suite | Control diffs / Knuth | None | **EXPLORED** | Adopted for M1–M3 prototype |

---

## 4. Controls Evaluation

The custom search prototype was subjected to controls implemented in `scripts/z2_custom_search/test_controls.py`:

### 4.1 Positive Controls on $k=22$ Graphs ($\Gamma_3$ and $\Gamma_4$)

Strongly regular graphs with parameters $\operatorname{srg}(243, 22, 1, 2)$ ($m=11, k=22, \lambda=1, \mu=2$) possess 110 pair-orbits on $N(a)$ and serve as ground-truth testbeds for non-twin involutions.
- **$\Gamma_3$ ($|\operatorname{Aut}(\Gamma_3)| = 864$)**:
  - Partitioned into 3 vertex orbits under 6 verified generators: sizes 108, 108, and 27.
  - The vertex stabilizer on orbit 27 has $|\operatorname{Stab}| = 32$ and contains **exactly 1 involution fixing 1 vertex**.
  - Transporting across orbit 27 yields **exactly 27 non-twin involutions**.
  - Orbit profile on the 110 quotient pair-orbits: 46 kind-2 (twin), 32 kind-1, 32 kind-0a. Zero involutions are all-twin ($|K| = 23$).
- **$\Gamma_4$ ($|\operatorname{Aut}(\Gamma_4)| = 3888$)**:
  - Partitioned into 2 vertex orbits under 6 verified generators: sizes 162 and 81.
  - The vertex stabilizer on orbit 81 has $|\operatorname{Stab}| = 48$ and contains **exactly 1 involution fixing 1 vertex**.
  - Transporting across orbit 81 yields **exactly 81 non-twin involutions**.
  - Orbit profile on the 110 quotient pair-orbits: 62 kind-2 (twin), 48 kind-1. Zero involutions are all-twin ($|K| = 31$).
- **Row-by-Row Prefix Pruning Verification**:
  - In `scripts/z2_custom_search/test_controls.py`, each of the 27 $\Gamma_3$ quotients and 81 $\Gamma_4$ quotients was evaluated row-by-row against the compiled C++ binary `z2_search` with `--fixed-prefix` and `--mode check` across all 110 rows. The 2026-11-01 rerun completed the 27 $\Gamma_3$ checks in 0.97 s and the 81 $\Gamma_4$ checks in 2.33 s (`exp/test_controls_out.txt`).
  - Every prefix of all 27 $\Gamma_3$ quotients and all 81 $\Gamma_4$ quotients passed all prefix pruning constraints (count bounds, linear block sums $(Ue)$, quadratic dot products $(U)$, partner constraints, and suffix capacities `rem_dot_cap` + `rem_block_cap`). The same run also reports `VERIFIED`, but check 9 (`is_canonical`) is vacuous because $G_r$ is empty; see the canonicity paragraph below.
- **Prefix Completion Experiments (on the $\Gamma_3$ Representative Quotient, Record 0)**:
  - $k = 105$ rows fixed: Solved in 0.000029 s of engine time (wall 0.027 s, 6 nodes visited; rerun 2026-11-01, `exp/investigate_k40_out.txt`). Emitted full $110 \times 110$ quotient matrix, independently verified against all conjuncts of `scripts/z2_quotient_cnf.py check_system` with 0 errors and 0 diffs against ground truth.
  - $k = 40$ rows fixed: Solved in 0.0013 s (wall 0.027 s, 71 nodes visited) with status `COMPLETED`, 1 solution. Emitted full $110 \times 110$ quotient matrix, independently verified against all conjuncts of `scripts/z2_quotient_cnf.py check_system` with 0 errors and 0 diffs against ground truth.
  - $k = 30$ rows fixed: Solved in 0.0488 s (wall 0.061 s, 81 nodes visited) with status `COMPLETED`, 1 solution. Verified with 0 errors under `check_system` and 0 diffs against ground truth.
  - $k = 20$ rows fixed: Solved in 0.1847 s (wall 0.199 s, 91 nodes visited) with status `COMPLETED`, 1 solution. Verified with 0 errors under `check_system` and 0 diffs against ground truth.
  - $k = 10$ rows fixed: Timed out at the harness cap of 300 s (status `TIMEOUT`, 1 node visited; candidate generation at depth 10 alone exceeds the cap). The audit asked for a 30 min allowance; this run used 300 s, so it is not a 30 min result.
  - $k = 0$ rows fixed (from scratch): Timed out at the harness cap of 60 s (status `TIMEOUT`, 1 node visited; treated as "no information"). This run also used less than the audit's 30 min allowance.
- **Canonicity of the $\Gamma_3/\Gamma_4$ Controls: Not Met (engine limitation)**:
  - The engine's `--mode check` calls `verify_row_pruning`, which includes `is_canonical` as check 9. However, `QuotientInstance::load_from_json` parses `E`, `mate`, `k_orbits` and `fixed_prefix`, and never populates `G_r`. In the JSON-loaded controls `G_r` is empty, so `is_canonical` returns `true` immediately. The 27 $\Gamma_3$ and 81 $\Gamma_4$ rows passed that check vacuously; it is not a canonicity test.
  - Reconstructing $G_r = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_{11}}(K)$ from each record's $K$ gives $|G_r| = 4,718,592$ for $\Gamma_3$ and $35,389,440$ for $\Gamma_4$ (orbit order $o = \operatorname{offset}(v_1) + 2(v_2-v_1-1) + b$).
  - For $\Gamma_3$ record 0, 294,912 group elements fix orbit 0. The known $Q$ is **not** canonical at row 0 under the engine's rule: one of those elements gives a lexicographically smaller row 0, differing in 26 entries. The image the engine would keep is therefore not $Q$. The same holds for $\Gamma_4$ record 0: 2,949,120 elements fix orbit 0, and the minimal row 0 differs in 18 entries. Evidence: `~/conway_scratch/custom_search_20261101/canonicity_check.py`, outputs `exp/canonicity_g3_0.txt` and `exp/canonicity_g4_0.txt`.
  - Finding that image requires a greedy canonicalization pass over $G_r$; it was not implemented. No canonicity control passed. This is a limitation of the engine at $m=11$, not a pruning failure. The canonicity filter is exercised only by the built-in $m=7$ types, for which no known quotient exists, so there is no positive canonicity control either.

### 4.2 Negative Controls on Certified UNSAT Configurations

The C++ search binary `z2_search` was evaluated in deterministic DFS (`--mode solve`) and Knuth random-walk (`--mode probe`) modes on certified UNSAT targets:
1. **Target $r19$ ($K \cong P_5 + P_2$, $K = \{0, 6, 11, 15, 20\}$)**:
   - Certified UNSAT at CNF scope in `31_ktype_triage.md` (CaDiCaL 60 s, core 62,326 clauses, drat-trim `s VERIFIED`).
   - Historical DFS Exploration (300 s): Exited with status `TIMEOUT` after visiting 1,136,158 nodes (maximum depth reached: 12; 0 solutions found).
   - 60 s Solve Rerun: Exited with status `TIMEOUT` after 60.02 s (221,542 nodes, depth 12; `exp/negctl_r19_scratch_60s.json`).
   - Knuth Probe (100 walks, 588.9 s): 100% of walks terminated by depth 9, yielding Knuth estimate $0.0000\text{e}+00$.
2. **Target $r18$ ($K \cong P_6$, $K = \{0, 6, 11, 15, 18\}$)**:
   - Certified UNSAT at CNF scope in `31_ktype_triage.md` (CaDiCaL 338 s, core 215,802 clauses, drat-trim `s VERIFIED`).
   - Historical DFS Exploration (300 s): Exited with status `TIMEOUT` after visiting 1,791,371 nodes (maximum depth reached: 12; 0 solutions found).
   - 60 s Solve Rerun: Exited with status `TIMEOUT` after 60.01 s (313,590 nodes, depth 12; `exp/negctl_r18_scratch_60s.json`).
   - Knuth Probe (20 walks, 64.6 s): 100% of walks terminated by depth 9, yielding Knuth estimate $0.0000\text{e}+00$.
3. **Target $kdeg3$ (Claw $K_{1,3}$ at vertex 0, $K = \{0, 1, 2\}$)**:
   - Certified UNSAT in Lean kernel by Theorem P' (`Z2Q0Deg3.noKDeg3`, **PROVED (choice-free)**).
   - Historical DFS Exploration (300 s): Exited with status `TIMEOUT` after visiting 1,519,211 nodes (maximum depth reached: 14; 0 solutions found).
   - 60 s Solve Rerun: Exited with status `TIMEOUT` after 60.00 s (323,461 nodes, depth 14; `exp/negctl_kdeg3_scratch_60s.json`).
   - Knuth Probe (20 walks, 10.6 s): 100% of walks terminated by depth 12, yielding Knuth estimate $0.0000\text{e}+00$.
4. **Fixed-Prefix Discriminating Attempt ($kdeg3$ vs $r02$)**:
   - A canonical two-row prefix was constructed from the $m=7$ quotient structure: row 0 has partner 1 and ones on the sign-1 orbits of the edge pairs among edges 2..6; row 1 has partner 0 and ones on the sign-0 orbits. The prefix passes the engine's `--mode check` for both $kdeg3$ and $r02$ (`exp/prefix_k2_check.txt`).
   - $kdeg3$ with this prefix: `TIMEOUT` after 1800.00 s, 9,744,005 nodes, maximum depth 15 (`exp/negctl_kdeg3_k2_1800s.json`).
   - $r02$ with the same prefix: `TIMEOUT` after 60.01 s, 153,525 nodes, maximum depth 10 (`exp/negctl_r02_k2_60s.json`).
   - The one-row prefix gave $kdeg3$ `TIMEOUT` at 60 s (390,526 nodes, depth 14) and $r02$ `TIMEOUT` at 60 s (212,561 nodes, depth 11).
   - The run does not separate the certified UNSAT type from the open type. No discriminating negative control was obtained.
- **Negative Control Verdict**: While Knuth random-walk probes died at intermediate depths, no deterministic DFS search completed within the time limit on $r19$, $r18$, or $kdeg3$, with or without the two-row prefix. In plain words, no negative control passed. Verification harness is implemented in `scripts/z2_custom_search/test_controls.py`; the 300 s historical counts are its printed baselines (`exp/test_controls_out.txt`), and the 60 s reruns are saved as `exp/negctl_*_scratch_60s.json`.

---

## 5. Open Type r02 Measurement and Benchmarking

Open K-type $r02$ represents the 2-edge path $P_3$ ($|K| = 2$, bits $[0, 6]$ in `repTab`). Its symmetry group $G_2 = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_7}(P_3)$ has order $|G_2| = 128 \times (2 \times 24) = 6,144$.

### 5.1 Exact Top-Level Branch Counts

Executing an exact branch count to Depth 3 (`z2_search --graph-type r02 --mode count --max-depth 3`) under `nice -n 10` produced:
- `nodes_visited`: 12,555,383 nodes.
- `elapsed_seconds`: 555.65 s (9.26 minutes).
- `throughput`: **22,595.8 nodes/second** ($8.1345 \times 10^7$ nodes/CPU-hour).
- **Branching Breakdown by Depth**:
  - **Depth 0 (Root)**: 1 node.
  - **Depth 1 (Row 0)**: 25 candidate rows ($b_0 = 25$).
  - **Depth 2 (Row 1)**: 25 candidate prefixes ($b_1 = 1.00$). For each Row 0 choice, Row 1 is a kind-2 partner in $K=\{0, 6\}$, collapsing Row 1 choices to exactly 1 candidate per prefix.
  - **Depth 3 (Row 2)**: **12,555,332 exact candidate prefixes**!
  - **Effective Branching Factor $b_2$**:
    $$b_2 = \frac{12,555,332}{25} = \mathbf{502,213.28\text{ candidate rows per prefix}}.$$

The symmetry group $G_2$ compresses the top two rows to 25 prefixes, but at Row 2 (which is off $K$), the combination of 1 partner orbit and 10 ones across 39 free columns explodes into over 500,000 admissible completions per branch.

### 5.2 Knuth Random-Walk Sizing Probes on $r02$

To determine whether intermediate $(U)$ constraints terminate this explosion, Knuth random-walk probes were conducted across 80 independent walks in three distinct batches (`worker_m3_sizing`):
- **Run A ($N=10$, Seed 20261101)**: Elapsed 194.2 s; mean tree size $= 4.25 \times 10^{23}$, median $= 2.33 \times 10^{22}$. All walks dead by depth 11.
- **Run B ($N=20$, Seed 20261102)**: Elapsed 410.2 s; mean tree size $= 1.10 \times 10^{23}$, median $= 5.06 \times 10^{22}$. All walks dead by depth 9.
- **Run C ($N=50$, Seed 20261103)**: Elapsed 1,309.8 s; mean tree size $= 3.52 \times 10^{23}$, median $= 1.31 \times 10^{23}$. All walks dead by depth 9.

#### Aggregated 80-Sample Statistics:
- **Combined Mean Tree Size**: **$3.0077 \times 10^{23}$ nodes**.
- **Combined Median Tree Size**: **$1.3079 \times 10^{23}$ nodes**.
- **Path Termination Distribution**:
  - Depth 7: 12 walks (15.0%)
  - Depth 8: 29 walks (36.2%)
  - Depth 9: 38 walks (47.5%)
  - Depth 10: 0 walks (0.0%)
  - Depth 11: 1 walk (1.2%)
  - Depths 12–42: 0 walks (0.0%)
  - **Survival Rate**: 100% of walks terminated at dead ends by depth 11 (98.8% by depth 9). Exactly 0 walks reached depth 42.

#### Effective Branching Factor Profile ($N=80$):

| Depth $d$ | Mean Branching $b_d$ | Estimated Nodes at Depth $d$ ($\hat{N}_d$) | Surviving Walks ($N=80$) |
|---|---:|---:|---:|
| 0 | 25.00 | $1.00 \times 10^0$ | 80 / 80 (100.0%) |
| 1 | 1.00 | $2.50 \times 10^1$ | 80 / 80 (100.0%) |
| 2 | 526,457.93 | $2.50 \times 10^1$ | 80 / 80 (100.0%) |
| 3 | 147,902.08 | $1.32 \times 10^7$ | 80 / 80 (100.0%) |
| 4 | 22,337.19 | $1.93 \times 10^{12}$ | 80 / 80 (100.0%) |
| 5 | 1,815.65 | $4.17 \times 10^{16}$ | 80 / 80 (100.0%) |
| 6 | 344.35 | $5.97 \times 10^{19}$ | 80 / 80 (100.0%) |
| 7 | 17.97 | $1.28 \times 10^{22}$ | 80 / 80 (100.0%) |
| 8 | 3.13 | $1.55 \times 10^{23}$ | 68 / 80 (85.0%) |
| 9 | 1.00 | $1.27 \times 10^{23}$ | 39 / 80 (48.8%) |
| 10 | 1.00 | $3.09 \times 10^{21}$ | 1 / 80 (1.2%) |
| 11 | 0.00 | $3.09 \times 10^{21}$ | 1 / 80 (1.2%) |
| $\ge 12$ | 0.00 | $0.00$ | 0 / 80 (0.0%) |

### 5.3 Projected Compute Cost

At the engine's measured throughput of $22,595.8\text{ nodes/s} = 8.1345 \times 10^7\text{ nodes/CPU-hour}$:
$$\text{Projected Cost (Mean)} = \frac{3.0077 \times 10^{23}\text{ nodes}}{8.1345 \times 10^7\text{ nodes/CPU-hour}} = \mathbf{3.70 \times 10^{15}\text{ CPU-hours}}.$$
$$\text{Projected Cost (Median)} = \frac{1.3079 \times 10^{23}\text{ nodes}}{8.1345 \times 10^7\text{ nodes/CPU-hour}} = \mathbf{1.61 \times 10^{15}\text{ CPU-hours}}.$$

Even with an aggressive, hypothetical $100\times$ software acceleration (yielding $2.26 \times 10^6$ nodes/s via precomputed stabilizer chains), the mean runtime would remain $3.7 \times 10^{13}$ CPU-hours.

### 5.4 Reference to Note 44 (Plain CDCL Cube-and-Conquer)

In Note 44 (`44_cost_estimate.md`), Knuth random probes using CaDiCaL 2.1.3 on the Lean-bridged CNF for $r02$ yielded a leaf median of 137 h and a leaf mean of $4.99 \times 10^5$ h ($90\%$ bootstrap interval: $2.4 \times 10^4$ to $1.13 \times 10^6$ h), with Note 44 explicitly emphasizing that the confidence interval spans most of the mean and that neither figure constitutes a budget.

### 5.5 Measured Branching Profile and Termination Analysis

The measured branching profile is: depth 0 = 1, depth 1 = 25, depth 2 = 25, depth 3 = 12,555,332 nodes ($b_2 = 502,213.28$). In the 80 Knuth walks, termination was concentrated at depths 8 and 9 (12 walks at depth 7, 29 at depth 8, 38 at depth 9, 1 at depth 11); 100% died by depth 11. The probes record where walks die, not which constraint causes each death.

---

## 6. Go/No-Go Verdict and Operational Feasibility

### 6.1 Feasibility Assessment Across Compute Platforms

| Compute Platform | Available Resource Budget | Projected Cost for $r02$ | Deficit / Shortfall Factor | Feasibility Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **Local Mac** (Apple Silicon) | 0.5 to 4 CPU-hours | $3.70 \times 10^{15}$ CPU-hours | **$10^{15}\times$ shortfall** | **Infeasible** |
| **Omarchy Server** (Dedicated) | 16 cores $\times$ 1 month = 11,520 h | $3.70 \times 10^{15}$ CPU-hours | **$3.2 \times 10^{11}\times$ shortfall** | **Infeasible** |
| **RES Supercomputer Allocation** | $10^5$ to $10^6$ CPU-hours | $3.70 \times 10^{15}$ CPU-hours | **$3.7 \times 10^9\times$ shortfall** | **Infeasible** |

### 6.2 Prototype Assessment

Row-by-row orderly generation on the even quotient matrix with prefix checks of $(U)$ and $(Ue)$, without lookahead or incremental sign completion $(S)$, is not feasible for open type $r02$ due to an estimated search tree size of order $10^{23}$ nodes. This assessment applies strictly to the current prototype implementation, and because positive control solving from scratch remains incomplete, the sizing estimate reflects an unvalidated engine.

### 6.3 Recommended Pivot: Hybrid Domain-Lookahead Cuber (Option A)

For this prototype, custom search should not be used as an autonomous solver. The algebraic and symmetry insights developed in this work could at most operate within Option A:
1. **Shallow Cubing Only ($d \le 2$)**:
   - The depth-3 count gives 25 prefixes at depth 1 and 25 at depth 2; $G_2$ reduces the first two levels to those 25 branches.
   - The custom search could emit these 25 prefixes (or a shallow set of partner-orbit cubes) as assumptions into the Lean-bridged CNF encodings (`cnfZ2KN r ss`).
2. **Delegation to CDCL Solvers**:
   - Each leaf cube must be handed off to CaDiCaL 2.1.3 or Kissat 4.0.4.
   - CDCL solvers will navigate the combinatorial subtrees rather than the chronological backtracking of the prototype.
3. **Formal Verification via DRAT**:
   - Solvers emit DRAT proof logs, which are verified by `drat-trim -t` and checked into Lean via `unsat_of_cubes` to achieve **PROVED (choice-free)** status.

---

## 7. Four-State Taxonomy Table

In strict accordance with the mandatory operational taxonomy defined in `AGENTS.md` and `GEMINI.md`, all components, datasets, and measurements relating to this custom search work are classified below:

| Component / Artifact | Operational State | Verification Evidence / Reference | Operational Scope / Notes |
| :--- | :--- | :--- | :--- |
| C++ Search Prototype (`scripts/z2_custom_search/`) | **EXPLORED** | Apple Clang 17.0.0 (`-O3 -std=c++17`) | Standalone prototype binary; orderly generator on even quotient |
| Controls Verification Suite (`test_controls.py`) | **EXPLORED** | `scripts/z2_custom_search/test_controls.py`, `exp/test_controls_out.txt` | Validates prefix pruning on 27 $\Gamma_3$ and 81 $\Gamma_4$ quotients; records negative control timeouts |
| Positive Controls on $\Gamma_3$ (27 quotients) | **EXPLORED** | `test_controls.py`, `ctl_cache.pkl` | All 27 quotients pass C++ engine prefix pruning at all 110 rows; completions for $k=40, 30, 20$ certified with 0 errors |
| Positive Controls on $\Gamma_4$ (81 quotients) | **EXPLORED** | `test_controls.py`, `ctl_cache.pkl` | All 81 quotients pass prefix pruning at all 110 rows |
| Negative Controls ($r19, r18, kdeg3$) | **EXPLORED** | DFS logs (300 s / 60 s / 1800 s) | All deterministic DFS runs timed out, including a two-row $kdeg3$ prefix at 1800 s; no negative control passed |
| $r02$ Exact Top-Level Count ($d_3 = 12,555,332$) | **EXPLORED** | `r02_count_depth3.json` (555.65 s) | Top-level branch enumeration in C++ ($b_2 = 502,213.28$) |
| $r02$ Knuth Sizing ($3.01 \times 10^{23}$ nodes) | **EXPLORED** | 80 random-walk samples (`analyze_sizing.py`) | Statistical tree size estimate, 100% dead by depth 11 |
| Note 44 CDCL Probes ($4.99 \times 10^5$ CPU-hours) | **EXPLORED** | `44_cost_estimate.md` (`probes.jsonl`) | CaDiCaL 2.1.3 random probes on streamed CNF (median 137 h, mean $4.99\cdot 10^5$ h; not a budget) |
| Master Hypothesis $hZ2$ | **PENDING** | Open mathematical problem | No complete refutation exists |
| Sparse K-types $r00$–$r07$ | **PENDING** | Open subproblems of $hZ2$ | None refuted; remain open |

Canonicity of the $\Gamma_3/\Gamma_4$ controls is not a row in this table because the image search was **not run**. The `--mode check` canonicity call is vacuous on the JSON instances ($G_r$ empty), and the known $Q$ is not canonical at row 0; see §4.1. This is a limitation of the engine at $m=11$.

---

## 7b. Epistemological and Methodological Assessment

This assessment summarizes the methodological rigor of the investigation:
1. **Falsifiability and Controls**: The custom search engine was evaluated against positive controls ($\Gamma_3$, $\Gamma_4$) and negative controls ($r19, r18, kdeg3$). The prefix validation of the 27 and 81 non-twin involutions showed that the engine's pruning constraints do not over-prune on known graphs; the canonicity filter was not exercised because the JSON instances carry no $G_r$ (§4.1). The negative control runs timed out, so the engine did not refute a certified UNSAT type in the allotted time.
2. **Independent Convergence**: The exact branch count at Depth 3 ($12,555,332$ nodes, $b_2 = 502,213$) independently validated the Knuth random-walk estimator's initial branching measurement ($b_2 \approx 5.26 \times 10^5$), establishing that the Knuth probe accurately captured the top-level combinatorial explosion.
3. **Statistical Robustness**: Sizing estimates were aggregated across 80 independent walks with three different seeds, showing consistent dead-end collapse between Depths 8 and 10 and indicating that the $10^{23}$-node order of magnitude is stable for this prototype.
4. **Radical Transparency**: The findings are presented without euphemism: this prototype cannot serve as an autonomous solver, given the estimated $10^{23}$-node tree and the absence of non-chronological backjumping. The estimate comes from an engine whose positive control from scratch did not finish.

---

## 8. What Was Not Done

In compliance with `AGENTS.md` radical honesty, the following steps were deliberately **not performed**:
1. **No Runs on Omarchy**: In strict adherence to the dispatch guardrails, no SSH connections or processes were launched on the remote server omarchy. All measurements were conducted locally on the Mac development host under `nice -n 10` and `caffeinate -i`.
2. **No Full Depth-42 Exhaustive Search on $r02$**: An exhaustive deterministic traversal of the full $r02$ quotient tree was not attempted, as the Knuth estimate puts it at $3.70 \times 10^{15}$ CPU-hours.
3. **No Incremental Sign Completion ($S$) Engine**: Level 2 sign consistency $(S): S^2 + S = 12I - G$ was evaluated only at completed quotient leaves, not incrementally at depths 3–6. An incremental linear algebra / ILP engine was not implemented due to its severe throughput penalty.
4. **No New Lean Proofs for Quotient Trees (Option B)**: No formalization of orderly generation or canonical augmentation was attempted in Lean 4. Option B was rejected as too large for this campaign.
5. **No DRAT Proof Generation from Custom Search**: The C++ search engine does not emit DRAT resolution proofs for its domain cuts. Without a proof-producing resolution or pseudo-Boolean engine, the cuts are not RUP/RAT steps that `drat-trim` can check; no such engine was built.
6. **No Execution of an Option A Campaign**: While the Domain-Lookahead Cuber pivot was formulated, no large-scale cubing campaign against `cnfZ2KN` was launched during this milestone.
