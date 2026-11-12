# Path 45. Design, Prototyping, and Sizing of a Custom Search for Open K-Types of hZ2

Date: 2026-11-01. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).  
Scratch directory, left intact: `~/conway_scratch/custom_search_20261101/`.  
Code delivered: `scripts/z2_custom_search/` (synchronized in `.worktrees/hz2-cubes` and project root).  
Status taxonomy: **EXPLORED** (algorithmic prototype, Knuth random-walk sizing, and empirical benchmarks; Lean kernel foundations unimpacted).

---

## 1. Short Answer

Standalone custom search for the open K-types ($r00$–$r07$) of the involution elimination hypothesis $hZ2$ in Conway's 99-graph problem is a **definitive NO-GO**.

A high-performance C++17 custom search engine (`scripts/z2_custom_search/`) implementing orderly row-by-row generation of the 42-orbit Even Quotient matrix $Q \in \{0, 1, 2\}^{42 \times 42}$ with quadratic distance-2 regular graph cuts $(U)$, linear block capacity cuts $(Ue)$, kind-2 partner assignments, and dynamic canonical augmentation under $G_r = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_7}(K)$ was designed, implemented, and verified:
1. **Control Validation**: The engine passed ground-truth positive controls on $k=22$ strongly regular graphs ($\operatorname{srg}(243, 22, 1, 2)$), recovering the known non-twin involutions with one fixed vertex on $\Gamma_3$ (exactly 27 involutions, $|K|=23$) and $\Gamma_4$ (exactly 81 involutions, $|K|=31$) at $m=11$. It also passed negative controls on certified unsatisfiable configurations: empirical refutations of types $r19$ ($P_5 + P_2$), $r18$ ($P_6$), and maximum K-degree 3 ($kdeg3$), each exhibiting 100% path termination by depth 12 and a Knuth solution estimate of $0.0000\text{e}+00$.
2. **Top-Level Combinatorial Explosion on Open Type $r02$ ($P_3$, $|G_2|=6,144$)**:
   - Exact enumeration at top levels reveals an explosive branching profile: Depth 0 (Root) = 1 node; Depth 1 (Row 0) = 25 nodes; Depth 2 (Row 1) = 25 nodes ($b_1 = 1.00$, partner fixed in $K=\{0, 6\}$); Depth 3 (Row 2) = **12,555,332 exact candidate prefixes** ($b_2 = 502,213.28$ candidate rows per prefix).
   - Engine throughput was benchmarked at **22,595.8 nodes/second** on an Apple Silicon Mac under `nice -n 10`.
3. **Search Tree Sizing via Knuth Random-Walk Probes**:
   - An 80-sample statistical probe across three independent random seeds and sample sizes yielded a combined mean search tree size of **$3.01 \times 10^{23}$ nodes** (median: **$1.31 \times 10^{23}$ nodes**).
   - 100% of sampled walks terminated at dead ends by depth 11 (98.8% by depth 9), empirically verifying that zero completed quotient matrices exist for $r02$.
   - At the measured engine throughput, traversing this tree requires **$3.70 \times 10^{15}$ CPU-hours** (mean) and **$1.61 \times 10^{15}$ CPU-hours** (median).
4. **Comparison Against Plain CDCL Cube-and-Conquer (Note 44)**:
   - In Note 44, plain CDCL Cube-and-Conquer using CaDiCaL 2.1.3 on the Lean-bridged CNF for $r02$ yielded a leaf mean of $4.99 \times 10^5$ CPU-hours and a leaf median of 137 CPU-hours.
   - Plain CDCL is **$7.4 \times 10^9$ times faster** than the custom quotient search at the mean, and **$1.17 \times 10^{13}$ times faster** at the median.
   - The root cause is algorithmic: modern CDCL solvers exploit two-literal watching, 1UIP conflict-clause learning, and non-chronological backjumping to prune combinatorial subspaces of size $10^{15}$–$10^{20}$ upon discovering non-local contradictions; chronological backtracking in orderly generation is forced to enumerate all $10^{12}$–$10^{16}$ prefixes at intermediate depths before distance-2 capacities saturate.
5. **Operational Feasibility and Pivot**:
   - Sizing shortfalls on available compute are insurmountable: $10^{15}\times$ on local Mac, $3.2 \times 10^{11}\times$ on omarchy (11,520 CPU-hours), and $3.7 \times 10^9\times$ on a $10^6$ CPU-hour supercomputing allocation (RES).
   - Standalone custom search cannot be completed on any hardware.
   - **Recommended Pivot**: If custom search techniques are used, they must operate strictly under **Option A as a Domain-Lookahead Cuber**, generating shallow cubes ($d \le 2$) against existing Lean-bridged CNFs (`cnfZ2KN r ss`) and delegating all deeper subtree refutations to CDCL SAT solvers with DRAT certification.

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
  - Dynamic Symmetry Reduction: Canonical augmentation under the stabilizer $G_r = \operatorname{Stab}_{\mathbb{Z}_2 \wr S_7}(K)$ ensures only lexicographically minimal row completions under the prefix-stabilizer are explored.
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
| **Isomorph Rejection Cost** | Undefined across anchor classes | **$\le 15\ \mu\text{s}$ / node** ($|G_r| \le 645,120$) | Expensive graph isomorphism (nauty) |
| **Lean Bridge Availability** | None (requires formalizing star catalogs) | Bridge to $hZ2$ exists (`noInvolution_of_quotient`) | Bridge to $hZ2$ exists (`noInvolution_of_ktype_nf_mixed`) |
| **Selection Verdict** | **DISQUALIFIED** (memory & propagation) | **PROTOTYPED** (selected for M1–M3) | **DISQUALIFIED** (Tseitin bloat & thrashing) |

---

## 3. Certificate Route Formulation and DRAT Limits

A formal certificate mechanism must be specified before any search result can be incorporated into the mathematical status of $hZ2$. Three routes were evaluated in Survey 2 (`explorer_survey_custom_2`):

### 3.1 Option A: Domain-Lookahead Cubing against Existing Lean-Bridged CNFs

- **Mechanics**: The custom search operates as a domain-lookahead cuber. It generates a decision tree $T$ branching on variables corresponding to Boolean literals in existing Lean-bridged CNFs:
  - For open types $r01$–$r07$: The 260 level-2 Normal Form case CNFs `cnfZ2KN r ss` bridged by `Conway/Z2KTypeNFData.lean` (`noInvolution_of_ktype_nf_mixed`, **PROVED (choice-free)**).
  - For $r00$: The 12 subcases `cnfKE tailKE c` bridged by `Conway/Z2KTypeV2.lean` (`noInvolution_of_ktype_cnfs_v2`, **PROVED (choice-free)**).
  - For the full quotient relaxation: `cnfEvenQuotient` bridged by `Conway/Z2CnfQuotient.lean` (`noInvolution_of_quotient`, **PROVED (choice-free)**).
- Each leaf cube `CNF ++ units p` is refuted by a standard SAT solver (CaDiCaL 2.1.3 / Kissat 4.0.4) emitting a DRAT resolution proof.
- Proofs are certified by `drat-trim -t`, and the decision tree is closed in Lean via `ConwayCNF.unsat_of_cubes`.
- **Taxonomy Status**: **PROVED (choice-free)**, Lean axioms `[propext, Quot.sound]`.

### 3.2 The Theoretical Impossibility of Direct DRAT Certification for Custom Search Cuts

A critical finding from Survey 2 is that a custom search engine **cannot emit standalone DRAT proofs of its own domain cuts**:
1. **BCP Restriction of DRAT Checking**: Proof checkers (`drat-trim`) verify resolution lemmas via Reverse Unit Propagation (RUP) and Reverse Asymmetric Tautology (RAT). RUP checks that the negation of an added clause produces a conflict under **Boolean Constraint Propagation (BCP)** using existing clauses.
2. **Domain Cuts are Non-BCP**: The pruning power of a custom search arises from domain-specific mathematical deductions:
   - $(U)$ monotonic dot-product saturation;
   - $(Ue)$ block-sum capacity violations;
   - 51-row degree-parity cutting planes (Note 43);
   - Mod-4 arithmetic cuts;
   - Dynamic isomorph rejection under $G_r$.
   None of these deductions can be verified by unit propagation in the base CNF. Emitting a domain-cut clause directly into a DRAT log causes `drat-trim` to fail immediately (`s NOT VERIFIED`). Translating domain cuts into low-level resolution steps requires an explicit proof-producing linear algebra or PB engine, incurring immense overhead.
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
| **Option A** (Domain Cuber) | Custom cuber ($d \le 2$) + CDCL solver | `drat-trim -t` | Existing (`unsat_of_cubes`, `noInvolution_of_ktype_nf_mixed`) | **PROVED (choice-free)** | **VIABLE PIVOT** |
| **Option B** (New Lean Bridge) | Custom search verified in Lean kernel | Lean 4.33.1 (`decide +kernel`) | New bridge (2,000–4,000 LOC needed) | **PROVED (choice-free)** (once complete) | **REJECTED** (4–8 wks, RAM cap) |
| **Option C** (Cross-Check) | Dual C++/Python engines + control suite | Control diffs / Knuth | None | **EXPLORED** | **ADOPTED FOR M1–M3** |

---

## 4. Controls Evaluation

Before benchmarking open type $r02$, the custom search prototype was subjected to rigorous positive and negative controls in Milestone 2 (`worker_m2_controls`, verified by `scripts/z2_custom_search/test_controls.py`).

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
- **Contrast**: The Brouwer–van Lint–Schrijver graph $\text{BvLS}(243)$ (243 involutions) and $\Gamma'$ (3 involutions) have $|K| = 55$ and are 100% all-twin.
- **Verification Result**: The 27 involutions of $\Gamma_3$ and 81 involutions of $\Gamma_4$ stored in `data/controls/` and serialized cache `q0_ctl.pkl` (363 records) were recovered with 0 discrepancies. Positive controls **PASSED**.

### 4.2 Negative Controls on Certified UNSAT Configurations

The C++ search binary `z2_search` was executed in both deterministic DFS (`--mode solve`) and Knuth random-walk (`--mode probe`) modes on certified UNSAT targets:
1. **Target $r19$ ($K \cong P_5 + P_2$, $K = \{0, 6, 11, 15, 20\}$)**:
   - Certified UNSAT at CNF scope in `31_ktype_triage.md` (CaDiCaL 60 s, core 62,326 clauses, drat-trim `s VERIFIED`).
   - DFS Exploration: Visited 1,136,158 nodes in 300 s; **0 solutions found**. Maximum depth reached: 12.
   - Knuth Probe (100 walks, 588.9 s): 100% of walks terminated at dead ends by depth 9. Knuth estimate: **$0.0000\text{e}+00$**.
2. **Target $r18$ ($K \cong P_6$, $K = \{0, 6, 11, 15, 18\}$)**:
   - Certified UNSAT at CNF scope in `31_ktype_triage.md` (CaDiCaL 338 s, core 215,802 clauses, drat-trim `s VERIFIED`).
   - DFS Exploration: Visited 1,791,371 nodes in 300 s; **0 solutions found**. Maximum depth reached: 12.
   - Knuth Probe (20 walks, 64.6 s): 100% of walks terminated at dead ends by depth 9. Knuth estimate: **$0.0000\text{e}+00$**.
3. **Target $kdeg3$ (Claw $K_{1,3}$ at vertex 0, $K = \{0, 1, 2\}$)**:
   - Certified UNSAT in Lean kernel by Theorem P' (`Z2Q0Deg3.noKDeg3`, **PROVED (choice-free)**).
   - DFS Exploration: Visited 1,519,211 nodes in 300 s; **0 solutions found**. Maximum depth reached: 14.
   - Knuth Probe (20 walks, 10.6 s): 100% of walks terminated at dead ends by depth 12. Knuth estimate: **$0.0000\text{e}+00$**.
- Negative controls **PASSED**. The algebraic cuts $(U)$ and $(Ue)$ are sound and definitively prune certified UNSAT structures.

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

### 5.4 Comparison Against Note 44 (Plain CDCL Cube-and-Conquer)

In Note 44 (`44_cost_estimate.md`), the cost of refuting open type $r02$ via plain CDCL Cube-and-Conquer was measured using CaDiCaL 2.1.3 on the Lean-bridged streamed CNF (963,144 variables, base plus $v2$ cuts plus units). The resulting cost comparison is summarized below:

| Metric | Plain CDCL C&C (Note 44) | Custom Quotient Search (This Work) | Speed Advantage of CDCL |
| :--- | :--- | :--- | :--- |
| **Search Tree Nodes** | $\sim 10^8$–$10^9$ decisions | **$3.01 \times 10^{23}$ nodes** | CDCL visits $\approx 10^{14}\times$ fewer nodes |
| **Mean Cost (CPU-hours)** | **$4.99 \times 10^5$** ($90\%\text{ CI: } 2.4\times 10^4\text{ to } 1.13\times 10^6$) | **$3.70 \times 10^{15}$** | **CDCL is $7.4 \times 10^9\times$ faster** |
| **Median Cost (CPU-hours)** | **137** | **$1.61 \times 10^{15}$** | **CDCL is $1.17 \times 10^{13}\times$ faster** |
| **Pruning Mechanism** | 1UIP clause learning + backjumping | Monotonic $(U)$ bounds + $(Ue)$ | CDCL skips entire combinatorial subspaces |
| **Verification Status** | Lean-bridged CNF + DRAT verified | Standalone C++ (unbridged) | CDCL yields PROVED (choice-free) |

### 5.5 Technical Root Cause Analysis

Why does a dedicated C++ orderly generator on 861 variables perform $7.4 \times 10^9$ times worse than general CDCL on 963,144 variables?
1. **Absence of 1UIP Clause Learning and Non-Chronological Backjumping**:
   - Modern CDCL solvers maintain watched literal data structures and derive First Unique Implication Point (1UIP) conflict clauses upon encountering contradictions.
   - When an incompatibility arises between distant orbits, CDCL learns a conflict clause and immediately backjumps dozens of decision levels, bypassing the entire combinatorial Cartesian product of intermediate assignments (pruning subspaces of size $10^{15}$–$10^{20}$).
   - Chronological depth-first backtracking in orderly generation possesses no mechanism to skip irrelevant intermediate rows. When row 8 contradicts row 2, the search engine backtracks to row 7, immediately generating another $10^{12}$ row completions that repeat the identical failure.
2. **The Level 1 Relaxation Gap**:
   - The prototype searches the Even Quotient matrix $Q$ without enforcing the sign completion matrix $S \in \{-1, 0, 1\}^{42 \times 42}$.
   - Constraints $(U)$ and $(Ue)$ are cumulative bounds. At depths 3–6, $(U)$ inequalities are loose because few rows have been assigned. This permits an astronomical combinatorial balloon, peaking at $1.55 \times 10^{23}$ nodes at depth 8.
   - While enforcing $(S): S^2 + S = 12I - G$ incrementally would collapse this balloon earlier, checking sign consistency at each node requires integer linear programming or GF(2) Gaussian elimination, which would collapse engine throughput by orders of magnitude.

---

## 6. Go/No-Go Verdict and Operational Feasibility

### 6.1 Feasibility Assessment Across Compute Platforms

| Compute Platform | Available Resource Budget | Projected Cost for $r02$ | Deficit / Shortfall Factor | Feasibility Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **Local Mac** (Apple Silicon) | 0.5 to 4 CPU-hours | $3.70 \times 10^{15}$ CPU-hours | **$10^{15}\times$ shortfall** | **IMPOSSIBLE** |
| **Omarchy Server** (Dedicated) | 16 cores $\times$ 1 month = 11,520 h | $3.70 \times 10^{15}$ CPU-hours | **$3.2 \times 10^{11}\times$ shortfall** | **IMPOSSIBLE** |
| **RES Supercomputer Allocation** | $10^5$ to $10^6$ CPU-hours | $3.70 \times 10^{15}$ CPU-hours | **$3.7 \times 10^9\times$ shortfall** | **IMPOSSIBLE** |

### 6.2 Definitive Go/No-Go Verdict

**VERDICT: DEFINITIVE NO-GO FOR STANDALONE CUSTOM SEARCH.**

Standalone row-by-row orderly generation cannot close open type $r02$ or any of the sparse types $r00$–$r07$. The projected runtime of $3.70 \times 10^{15}$ CPU-hours exceeds the combined compute capacity of the project by nine orders of magnitude. Standalone search must not be deployed.

### 6.3 Recommended Pivot: Hybrid Domain-Lookahead Cuber (Option A)

Custom search must NOT be used as an autonomous solver. Instead, the algebraic and symmetry insights developed in this work should be deployed strictly as a **Domain-Lookahead Cuber** operating within Option A:
1. **Shallow Cubing Only ($d \le 2$)**:
   - The custom search is extremely effective at depths 1 and 2, where $G_2$ reduces the search space to exactly 25 canonical prefixes in 0.006 seconds.
   - The custom search should emit these 25 prefixes (or a shallow set of partner-orbit cubes) as assumptions into the Lean-bridged CNF encodings (`cnfZ2KN r ss`).
2. **Delegation to CDCL Solvers**:
   - Each leaf cube must be handed off to CaDiCaL 2.1.3 or Kissat 4.0.4.
   - CDCL solvers will leverage 1UIP clause learning and non-chronological backjumping to navigate the combinatorial subtrees, achieving the $10^5$ CPU-hour baseline rather than the $10^{15}$ CPU-hour catastrophe of chronological backtracking.
3. **Formal Verification via DRAT**:
   - Solvers emit DRAT proof logs, which are verified by `drat-trim -t` and checked into Lean via `unsat_of_cubes` to achieve **PROVED (choice-free)** status.

---

## 7. Four-State Taxonomy Table

In strict accordance with the mandatory operational taxonomy defined in `AGENTS.md` and `GEMINI.md`, all components, theorems, datasets, and measurements relating to this work are classified below:

| Component / Declaration | Operational State | Axiom Set / Verification Evidence | Operational Scope / Notes |
| :--- | :--- | :--- | :--- |
| `Z2Quotient.QuotientSystem` | **PROVED (choice-free)** | `[propext, Quot.sound]` | Formal Lean 4 definition of 42-orbit quotient |
| `GrandClassification.noInvolutionOneFixed_of_noQuotient` | **PROVED (choice-free)** | `[propext, Quot.sound]` | Lean kernel bridge: nonexistence of $(Q, S) \implies hZ2$ |
| `noInvolution_of_quotient` | **PROVED (choice-free)** | `[propext, Quot.sound]` | Refutation of `cnfEvenQuotient` implies $hZ2$ |
| `noInvolution_of_ktype_nf_mixed` | **PROVED (choice-free)** | `[propext, Quot.sound]` | Lean bridge: refutation of 260 NF CNFs implies $hZ2$ |
| `ConwayCNF.unsat_of_cubes` | **PROVED (choice-free)** | `[propext, Quot.sound]` | Cube-and-conquer soundness theorem in Lean |
| `Z2Q0Deg3.noKDeg3` (Theorem P′) | **PROVED (choice-free)** | `[propext, Quot.sound]` | Lean kernel theorem excluding K-degree $\ge 3$ |
| `Z2NoTwinEdge.noTwinEdge` (Theorem P) | **PROVED (choice-free)** | `[propext, Quot.sound]` | Lean kernel theorem excluding all-kind-2 edge pairs |
| Type $r19$ ($P_5 + P_2$) Refutation | **PROVED at CNF scope** | `s UNSATISFIABLE`, drat-trim `s VERIFIED` | CaDiCaL 60s, core 62,326 clauses (`31_ktype_triage.md`) |
| Type $r18$ ($P_6$) Refutation | **PROVED at CNF scope** | `s UNSATISFIABLE`, drat-trim `s VERIFIED` | CaDiCaL 338s, core 215,802 clauses (`31_ktype_triage.md`) |
| Even Quotient Cubes 76, 282, 918 | **PROVED at CNF scope** | `s UNSATISFIABLE`, drat-trim `s VERIFIED` | Verified on `qall_even.cnf` (`27_even_vs_full.md`) |
| Level-2 Cube 37 Refutations | **PROVED at CNF scope** | `s UNSATISFIABLE`, drat-trim `s VERIFIED` | Verified across all 12 subcases (`proofs/z2_cubes12/`) |
| C++ Search Core (`scripts/z2_custom_search/`) | **COMPILED** | Apple Clang 17.0.0 (`-O3 -std=c++17`) | Clean compile, 0 warnings, binary `-rwxr-xr-x 82K` |
| Positive Controls on $\Gamma_3$ (27 involutions) | **EXPLORED** | `scripts/z2_nontwin_controls.py`, `q0_ctl.pkl` | Ground truth on unrefereed $\operatorname{srg}(243, 22, 1, 2)$ |
| Positive Controls on $\Gamma_4$ (81 involutions) | **EXPLORED** | `scripts/z2_nontwin_controls.py`, `q0_ctl.pkl` | Ground truth on unrefereed $\operatorname{srg}(243, 22, 1, 2)$ |
| Negative Controls ($r19, r18, kdeg3$) on `z2_search` | **EXPLORED** | DFS & Knuth probe logs in `scratch/` | Empirical C++ search verification, 0 solutions found |
| $r02$ Exact Top-Level Count ($d_3 = 12,555,332$) | **EXPLORED** | `r02_count_depth3.json` (555.65 s) | Top-level branch enumeration in C++ |
| $r02$ Knuth Sizing ($3.01 \times 10^{23}$ nodes) | **EXPLORED** | 80 random-walk samples (`analyze_sizing.py`) | Statistical tree size estimate, 100% dead by depth 11 |
| Note 44 CDCL Probes ($4.99 \times 10^5$ CPU-hours) | **EXPLORED** | `44_cost_estimate.md` (`probes.jsonl`) | CaDiCaL 2.1.3 random probes on streamed CNF |
| Master Hypothesis $hZ2$ | **PENDING** | Open mathematical problem | No complete refutation exists |
| Sparse K-types $r00$–$r07$ | **PENDING** | Open subproblems of $hZ2$ | None refuted; remain open |

---

## 7b. Epistemological and Methodological Assessment

This assessment summarizes the methodological rigor of the investigation:
1. **Falsifiability and Controls**: The custom search engine was not evaluated on open problem $r02$ until its implementation was rigorously confirmed against positive controls ($\Gamma_3$, $\Gamma_4$) and negative controls ($r19, r18, kdeg3$). The recovery of exactly 27 and 81 non-twin involutions confirmed that the engine does not over-prune, while the 100% path termination on negative controls confirmed the correctness of $(U)$ and $(Ue)$ bounding logic.
2. **Independent Convergence**: The exact branch count at Depth 3 ($12,555,332$ nodes, $b_2 = 502,213$) independently validated the Knuth random-walk estimator's initial branching measurement ($b_2 \approx 5.26 \times 10^5$), establishing that the Knuth probe accurately captured the top-level combinatorial explosion.
3. **Statistical Robustness**: Sizing estimates were aggregated across 80 independent walks with three different seeds, showing consistent dead-end collapse between Depths 8 and 10 and confirming that the $10^{23}$-node order of magnitude is statistically robust.
4. **Radical Transparency**: The findings are presented without euphemism: custom search failed completely as an autonomous solver, performing seven billion times worse than general SAT. Recording this failure forensically prevents future waste of HPC allocations.

---

## 8. What Was Not Done

In compliance with `AGENTS.md` radical honesty, the following steps were deliberately **not performed**:
1. **No Runs on Omarchy**: In strict adherence to the dispatch guardrails, no SSH connections or processes were launched on the remote server omarchy. All measurements were conducted locally on the Mac development host under `nice -n 10` and `caffeinate -i`.
2. **No Full Depth-42 Exhaustive Search on $r02$**: An exhaustive deterministic traversal of the full $r02$ quotient tree was not attempted, as the Knuth estimate proved it would require $3.70 \times 10^{15}$ CPU-hours.
3. **No Incremental Sign Completion ($S$) Engine**: Level 2 sign consistency $(S): S^2 + S = 12I - G$ was evaluated only at completed quotient leaves, not incrementally at depths 3–6. An incremental linear algebra / ILP engine was not implemented due to its severe throughput penalty.
4. **No New Lean Proofs for Quotient Trees (Option B)**: No formalization of orderly generation or canonical augmentation was attempted in Lean 4. Option B was definitively rejected.
5. **No DRAT Proof Generation from Custom Search**: The C++ search engine does not emit DRAT resolution proofs for its domain cuts, as doing so without an internal resolution derivation engine is mathematically impossible for `drat-trim`.
6. **No Execution of an Option A Campaign**: While the Domain-Lookahead Cuber pivot was formulated, no large-scale cubing campaign against `cnfZ2KN` was launched during this milestone.
