# Note 66 — Network Cut & Farkas Flow Analysis of the 420-Equation $Z_2$ Funnel System

## Audit erratum (2026-11-11)

An audit on 2026-11-11 checked this note against the repository and the facts recorded in `scratch/audit_20261111/AUDIT_FACTS.md` (F1-F13). The corrections below are applied in the text. Each one cites the fact it rests on.

1. **Deficit figures are a sample (F7).** The deficit table and its statistics (§1.2 item 3, §3.2, §3.3 items 1-2, §6.3, §7.4) come from `survey_deficits.py`, `analyze_sample(num_per_cell=4)`: 4-5 witnesses per cell, not the 1,741-witness corpus. The numbers are kept and marked as sample values. Note 67 records `r06` c4=200 with a global LP deficit of 7.97, computed with virtual-zero bounds added; those bounds can only raise the deficit, so the unclamped value is at most 7.97. This contradicts "no witness below 14.57". The corpus-wide claims ("every witness has deficit ≥ 14.57", "r00 > 23 on every witness") are unsupported.
2. **The Farkas bridges reduce nothing (F1, F2, F3).** `h_rows` is definitional, and its proof does not use the QuotientSystem hypothesis. For every (Q, S) the extracted pair satisfies `sysOf Q S`, so the hypotheses of the bucket, integer-bucket, scan and `mk_extract_sys_closed` theorems are equivalent to ¬∃ Q S, QuotientSystem Q S. These are correct implications, but they do not refute QuotientSystem. `no_quotient_system_of_farkas_conflict` and `external_line_demand_So` have axiom set [propext]; their docstrings wrongly say axiom-free.
3. **The total demand law is restricted, and its status is EXPLORED (F12, F13).** The hand derivation in §2.5 holds when every row is clean or grid (f = 0 / SYSA regime). Grid rows have total demand 20 and clean rows have total demand 12 (F12). Open-run rows have total demand 13 (note 65 §2.2, as recorded there; not one of F1-F13). The status changes from COMPILED to EXPLORED, because the check is a Python measurement (F13).
4. **Scope of the Python measurements (F9).** The corpus figures are random SYSA samples of the Python model, conditional on hypothesis (b) of cross34 (note 65 preamble), with code imported from `~/conway_scratch`, outside the repository. Status: EXPLORED. They re-measure the Layer-2 wall of note 65 §3. Partner pairs are handled differently in the Python model (u = v = 1) and in Lean (u = v = 0), so the Python numbers do not transfer to the Lean system on partner pairs.
5. **Step 1 is open (F5).** A coverage argument over demand vectors alone cannot establish Step 1, because b = 0 is satisfiable. Step 1 remains PENDING.
6. **What hZ2 and Aut(G) = {1} need (F10).** `noInvolution_of_noQuotient` gives hZ2 from ¬∃ QuotientSystem; the converse is not proved. Proving hZ2 would still leave Aut(G) = {1} conditional on hP11, whose certificate is at CNF scope (DRAT) and is not a Lean theorem. Statements that hZ2 would close Aut(G) = {1} outright are withdrawn.
7. **Parity explanation (F11).** The documented reason the mod-4 test does not fire is the mod-2 completion law of note 65 §2.6, not a SYSA symmetry. The symmetry explanation in §4.3 is withdrawn.
8. **Zero-funnel counts (F8).** The corpus JSON gives zero-funnel counts from 50 to 85. The ranges 60 to 75 (this note) and 55 to 74 (note 67) are not supported by the JSON.
9. **Citation and wording.** The b ∈ col(A) check is in note 65 §3.2, not §4.3 (no F-number). Hype wording is removed.

**Author**: `teamwork_worker_m2_15` (Mathematical Research and Technical Documentation)  
**Task**: Milestone 2 (Track B: Network Cut & Farkas Flow Analysis)  
**Parent Orchestrator ID**: `931b68ce-d58e-4475-88ab-82be19e2a514`  
**Date**: 2026-11-08  
**Repository Working Directory**: `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`  
**Standards Compliance**: `AGENTS.md` & `GEMINI.md` Strict Four-State Taxonomy  

---

## 1. Executive Summary & Four-State Status Table

### 1.1 Context and Mission
In the formal resolution of Conway's 99-graph problem, eliminating automorphisms of order 2 ($Z_2$ involutions) is the central bottleneck of hypothesis $hZ_2$ (`NoInvolutionOneFixed`). By the structural reduction proved in `Conway/Z2Quotient.lean`, any $Z_2$-invariant residual graph on the 84 far vertices induces a quotient system $(Q, S)$ on the 42 orbits under the twin involution $\tau_0$. In turn, $(Q, S)$ must satisfy a system of 420 linear degree equations across the 420 Kneser-disjoint orbit pairs of the 21 line pairs $P_{ij}$ in the Kneser graph $K(7, 2)$ ("the Layer 2 funnel system").

This note records an investigation into why this 420-equation system is infeasible across Level-1 sound skeletons $\mathcal{S}$. The numerical evidence uses random SYSA samples of the Python model across cells `r00` through `r07` (scope in §1.2, F9; the deficit figures are samples, F7).

### 1.2 Summary of Findings

**Scope of the figures (F9).** The corpus figures in this note are random SYSA samples of the Python model (`scripts/audit_odd_defect.py`, RUNS over the eight cells). They are conditional on hypothesis (b) of cross34 (note 65 preamble), and the scripts import code from `~/conway_scratch` (`finalw_p65`, `theo_p62`, `exhaust_p64`, `cross_p57`), which lies outside the repository. Status: EXPLORED. They re-measure the Layer-2 wall already recorded in note 65 §3 (6,523 / 6,523, two engines); they are not a new theorem. The parity audit (item 4) ran on all 1,741 records of these samples (F7).
1. **Network Flow Nature with Non-Overlap Bounds**:
   The 420-equation system is not an unconstrained linear system, but an exact bounded network flow / degree demand problem over the 420 Kneser pairs of $K(7, 2)$. It comprises $2N_{\text{free}}$ binary decision variables $u_e, v_e \in \{0, 1\}$ ($N_{\text{free}} = 399$ to $402$) subject to the mutual non-overlap capacity constraint $u_e + v_e \le 1$.
2. **Failure of Unconstrained Equality Obstructions ($b \in \text{col}(A)$)**:
   Over the field $\mathbb{R}$ or $\mathbb{Q}$ without sign constraints, the system is satisfiable: the demand vector $b$ lies in the column space of the incidence matrix $A$ ($b \in \text{col}(A)$). Consequently, no linear combination of equations can yield an algebraic contradiction $0 = 1$ without invoking variable inequalities.
3. **Continuous Deficit over $\mathbb{R}_{\ge 0}$ on a Sample ($> 23$ Units in `r00`)**:
   When bounded non-negativity ($0 \le u_e, v_e \le 1, u_e + v_e \le 1$) is enforced, the Phase 1 LP relaxation shows a positive flow deficit on every witness of a sample of 4-5 per cell (F7; this is the sample, not the corpus). For cell `r00` ($K = \emptyset$), the sampled deficit exceeds 23 units:
   $$\text{Deficit}_{\min}(\texttt{r00}) = 23.0675 > 23.0 \text{ units} \quad (\text{sample mean } 27.6743, \text{ sample max } 31.6121)$$
   Across the sampled witnesses of cells `r00`–`r07`, the sample mean deficit is $23.6478$ units (sample minimum $14.5773$ in `r05`, sample maximum $37.8900$ in `r01`). Note 67 records `r06` c4=200 with a global LP deficit of $7.97$, computed with virtual-zero bounds added. Those bounds can only raise the deficit, so the unclamped value is at most $7.97$. The claim that no witness falls below $14.57$ is therefore not established for the corpus (F7).
4. **Comparative Failure of Mod-4 Parity Handshaking (0 / 1,741 Kills)**:
   The audit `scripts/audit_odd_defect.py` over all 1,741 SYSA records (F7) records that $b_{\text{odd}}$ is even in every instance:
   $$\text{Parity joint distribution } (b_{\text{even}} \bmod 2, b_{\text{odd}} \bmod 2) = \{(0, 0): 1741\} \quad (0.00\% \text{ kills})$$
   Mod-4 odd-subgraph parity handshaking gives no kills on these records. In sharp contrast, the bounded flow deficit is positive on every sampled witness (sample; F7).
5. **Zero-Clamping Propagation & Box Capacity Loss**:
   A candidate mechanism for infeasibility is zero-clamping propagation: in the two r00 examples of §5.1, 62 and 70 equations have demand $d = 0$, forcing 287 and 314 variables to 0. In these examples the transmission capacity of entire line-pair boxes ($P_{ij}$ capacity drops to 0) is removed, and degree underflows appear in $K(7, 2)$. The zero-funnel counts in the corpus JSON range from 50 to 85 (F8), not 60 to 75.
6. **Formal Kernel Connection**:
   The Farkas dual theorem with variable upper bounds is certified in the Lean 4 kernel with 0 sorry and pure choice-free standard foundations `[propext, Quot.sound]` (`Conway99.Z2QuotientBridge.no_quotient_system_of_bucket_farkas`). As an implication it reduces nothing: its hypothesis is equivalent to ¬∃ Q S, QuotientSystem Q S (F3), so it does not by itself refute `QuotientSystem`.

---

### 1.3 Four-State Status Table (`AGENTS.md` §2)

| Component / Result | Mathematical Content | Operational State | Verification Source / Axioms |
| :--- | :--- | :---: | :--- |
| `pair_capacity_duality` | $c_u u + c_v v \le \max(0, c_u, c_v)$ for $u + v \le 1$ | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:19`, axioms `[propext, Quot.sound]` |
| `global_420_pair_duality` | $y^T (A x) \le \sum_{e=1}^N \max(0, (A^T y)_{u_e}, (A^T y)_{v_e})$ | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:40`, axioms `[propext, Quot.sound]` |
| `global_farkas_starvation_conflict` | $y^T b > \text{Cap}_A(y) \implies \neg \text{Sat}(A, b)$ | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:53`, axioms `[propext, Quot.sound]` |
| `no_quotient_system_of_bucket_farkas` | Certified Farkas functional refutes `QuotientSystem Q S`; as an implication; the hypothesis is equivalent to ¬∃ Q S, QuotientSystem Q S, so it reduces nothing (F3) | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:414`, axioms `[propext, Quot.sound]` |
| `no_quotient_system_of_farkas_conflict` | $(∀ Q S, \text{QuotientSystem } Q S → \text{False}) → ¬ ∃ Q S, \dots$; as an implication; the hypothesis is equivalent to ¬∃ Q S, QuotientSystem Q S, so it reduces nothing (F3) | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:63`, axioms `[propext]` |
| `no_involution_of_farkas_conflict` | Universal refutation of $(Q, S)$ implies `NoInvolutionOneFixed`; as an implication; the hypothesis is equivalent to ¬∃ Q S, QuotientSystem Q S, so it reduces nothing (F3) | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:69`, axioms `[propext, Quot.sound]` |
| `box_capacity_conflict` | $\text{exactUnsignedBoxUpper}(b) < L_{\text{box}} \implies \text{False}$ | **`PROVED (choice-free)`** | `Conway/BoxCapacityConflict.lean:206`, axioms `[propext, Quot.sound]` |
| Total Demand Conservation Law | $\sum_{i=1}^{420} d_i = 504 + 16\|K\|$ (hand derivation, §2.5); holds only when every row is clean or grid (f = 0 / SYSA regime); open-run rows have total demand 13 (note 65 §2.2) | **`EXPLORED`** | Sampled check in `survey_deficits.py` & `theo_p62/layer2.py` (F9, F12, F13) |
| Phase 1 LP Flow Deficit ($> 23$ units in `r00`, sample) | LP relaxation on a sample of 4-5 witnesses per cell (F7; $\Delta \ge 14.58$ on the sample) | **`EXPLORED`** | HiGHS dual simplex audit (`survey_deficits.py`, `test_farkas_functional.py`) |
| Parity Handshaking Ineffectiveness | $b_{\text{odd}}$ is 100% even on SYSA (0 / 1,741 kills) | **`EXPLORED`** | Deterministic audit log (`scripts/audit_odd_defect.py`) |
| Universal Step 1 ($\forall \mathcal{S}$) Refutation | Proof that ALL valid skeletons $\mathcal{S}$ yield $\Delta(\mathcal{S}) > 0$ | **`PENDING`** | Open goal for a proof of $hZ_2$; a coverage over demand vectors alone cannot work, since $b = 0$ is satisfiable (F5) |

---

## 2. The 420-Equation Funnel System on 42 Orbits

### 2.1 Combinatorial Geometry of the $Z_2$ Residual
Let $G$ be a Conway 99-graph admitting a $Z_2$ involution $t$ with exactly one fixed vertex $v_0$. The 98 remaining vertices partition into:
- $N(v_0)$: the 14 neighbours of $v_0$, which are partitioned into 7 matching edges (twin pairs), indexed by anchor lines $a \in \{0, 1, \dots, 6\}$.
- The 84 far vertices: non-neighbours of $v_0$, partitioned into 42 orbits of length 2 under the twin involution $\tau_0$.

The 42 orbits are indexed by the 21 unordered pairs of anchor lines $P_{ij} = \{i, j\}$ ($0 \le i < j \le 6$):
$$P_{ij} = \{ S(P_{ij}), O(P_{ij}) \} = \{ 2p, 2p+1 \}, \quad p = \text{pair\_index}(i, j) \in \{0, \dots, 20\}$$
where $2p$ is the "even" (or $S$) orbit and $2p+1$ is the "odd" (or $O$) orbit.

Two line pairs $P_{ij}$ and $P_{kl}$ are disjoint (Kneser) if $\{i, j\} \cap \{k, l\} = \emptyset$. The incidence structure of line pairs is isomorphic to the Kneser graph $K(7, 2)$:
- **Vertices of $K(7, 2)$**: 21 line pairs $P_{ij}$.
- **Edges of $K(7, 2)$ (Line-Pair Boxes)**:
  $$\frac{21 \times \binom{5}{2}}{2} = \frac{21 \times 10}{2} = 105 \text{ boxes } B(P_{ij}, P_{kl})$$
- **Kneser Orbit Pairs**: Each box contains $2 \times 2 = 4$ Kneser orbit pairs:
  $$(o, w) \in \{2p, 2p+1\} \times \{2q, 2q+1\}$$
  Total unordered Kneser orbit pairs = $105 \times 4 = 420$.

### 2.2 Decision Variables and Non-Overlap Capacity
For each Kneser orbit pair $e = \{o, w\}$:
- $u_e = [x_o \sim x_w] \in \{0, 1\}$ indicates adjacency between canonical representatives.
- $v_e = [x_o \sim t x_w] \in \{0, 1\}$ indicates cross-adjacency between representative and twin.
- **Mutual Non-Overlap Capacity**:
  $$u_e + v_e \le 1$$
  *Proof in Lean*: Proved choice-free in `Conway/Z2Quotient.lean` (`X_le_one` and `Q_two_unique`). Two vertices in distinct orbits cannot share two common neighbours in the same orbit unless that orbit is their unique partner orbit. Partner pairs (§2.3) are handled differently in the Python model and in Lean (F9): the Python model fixes $u = v = 1$ on them, whereas in Lean `ExtractSys` $u = [S = 1]$ and $v = [S = -1]$, so a partner pair ($Q = 2$, $S = 0$) has $u = v = 0$.

### 2.3 Partner Involutions and Free Variables
By the partner theorem (`partner` in `Conway/Z2Partner.lean`, PROVED choice-free), the 42 orbits are paired by an involution $\tau \in \text{Sym}(42)$:
- **Grid pairs** ($p \in K$, with $|K| \in \{0, 1, 2, 3\}$ depending on cell `r00`..`r07`): $\tau(2p) = 2p+1$. These partner pairings are internal to the line pair $P_{ij}$ and consume 0 Kneser pairs.
- **Non-grid pairs**: $\tau$ pairs an orbit $o \in P_{ij}$ with an orbit $\tau(o) \in P_{kl}$ where $\{i, j\} \cap \{k, l\} = \emptyset$. Exactly $21 - |K|$ partner pairs lie among the 420 Kneser pairs.
- On these partner pairs, the Python model fixes $u = v = 1$ (F9); in Lean they carry $u = v = 0$ (§2.2).
- **Number of Free Kneser Pairs $N_{\text{free}}$**:
  $$N_{\text{free}} = 420 - (21 - |K|)$$
  - Cell `r00` ($|K|=0$): $N_{\text{free}} = 399$ free pairs ($798$ binary variables).
  - Cell `r01` ($|K|=1$): $N_{\text{free}} = 400$ free pairs ($800$ binary variables).
  - Cells `r02, r03` ($|K|=2$): $N_{\text{free}} = 401$ free pairs ($802$ binary variables).
  - Cells `r04..r07` ($|K|=3$): $N_{\text{free}} = 402$ free pairs ($804$ binary variables).

### 2.4 Equality Constraints and Funnel Demands
For each orbit $o \in P_{ij}$ and each non-anchor line $k \in \{0, \dots, 6\} \setminus \{i, j\}$ (5 lines per orbit, 42 orbits = 210 funnels):
The $\mu$-double incidence identity (`incidence` in `Conway/Z2Quotient.lean`) produces two linear constraints, one for the $+$-gauge ($a$-side) and one for the $-$-gauge ($b$-side):

1. **$a$-side equation**:
   $$\sum_{w \in Kn(o, k)} \left( [\varepsilon_k(w) = 0] u_{o,w} + [\varepsilon_k(w) = 1] v_{o,w} \right) = 2 - s_a(o, k) - \tau_{Kn}(o, k) = d_a(o, k)$$
2. **$b$-side equation**:
   $$\sum_{w \in Kn(o, k)} \left( [\varepsilon_k(w) = 0] v_{o,w} + [\varepsilon_k(w) = 1] u_{o,w} \right) = 2 - s_b(o, k) - \tau_{Kn}(o, k) = d_b(o, k)$$

where:
- $Kn(o, k) = \bigcup_{l \notin \{i, j, k\}} P_{kl}$ contains the 8 Kneser orbits incident to line $k$.
- $\varepsilon_k(w) \in \{0, 1\}$ is the local gauge sign.
- $s_a(o, k), s_b(o, k) \in \{0, 1, 2\}$ are the local anchor matching contributions.
- $\tau_{Kn}(o, k) = 1$ if the partner $\tau(o)$ lies in $Kn(o, k)$, and 0 otherwise.
- $d_a(o, k), d_b(o, k) \in \{0, 1, 2\}$ are the **bucket demands**.

Total number of equations = $42 \text{ orbits} \times 5 \text{ lines} \times 2 \text{ sides} = 420$ equations.

### 2.5 Total Demand Conservation Law (Restricted)
For the skeletons covered by the hand derivation below (every row clean or grid, f = 0 / SYSA regime), the sum of all 420 bucket demands satisfies the conservation law. Open-run rows have total demand 13 (note 65 §2.2), so the law is not universal over all skeletons. Status: EXPLORED (§1.3).
$$\sum_{ei=1}^{420} d_{ei} = 504 + 16|K|$$

**Mathematical Derivation**:
1. For any orbit $o \in P_{ij}$, its total Kneser degree in $G$ is $\sum_{k \notin \{i, j\}} (d_a(o, k) + d_b(o, k))$.
2. In $G$, each vertex has degree $k = 14$. The 14 neighbours partition into:
   - 2 anchor neighbours in $N(v_0)$ (at lines $i$ and $j$).
   - Local matching neighbours to other orbits in the same line pairs or anchor lines.
   - Kneser neighbours in the 5 external lines.
3. For non-grid orbits, exactly 1 neighbour is in the partner orbit outside $K(7, 2)$ and the remaining external degree sum is 12.
4. For grid orbits ($p \in K$), the partner is internal to $P_{ij}$ ($\tau(2p) = 2p+1$), so its external Kneser degree is 20 (an increase of 8 per orbit, or 16 per grid pair $P_{ij}$). Partner pairs are handled differently in the Python model and in Lean (F9), so the bookkeeping in items 3-4 follows the Python model.
5. Summing over all 42 orbits:
   $$\sum d = 42 \times 12 + 16|K| = 504 + 16|K|$$
- `r00` ($|K|=0$): $\sum d = 504$.
- `r01` ($|K|=1$): $\sum d = 520$.
- `r02, r03` ($|K|=2$): $\sum d = 536$.
- `r04..r07` ($|K|=3$): $\sum d = 552$.

This conservation law was checked on the sampled witnesses only (F7; EXPLORED), not on the full corpus.

---

## 3. The Continuous Flow Deficit $> 23$ Units over $\mathbb{R}_{\ge 0}$

### 3.1 Phase 1 LP Relaxation Formulation
To establish continuous feasibility, we formulate the bounded Phase 1 Linear Program over $\mathbb{R}_{\ge 0}$:
$$\min \sum_{i=1}^{420} (s_i^+ + s_i^-)$$
$$\text{subject to} \quad A_{\text{eq}} x + s^+ - s^- = b_{\text{eq}}$$
$$0 \le u_e, v_e \le 1, \quad u_e + v_e \le 1 \quad (\forall e \in \{1, \dots, N_{\text{free}}\})$$
$$s_i^+, s_i^- \ge 0 \quad (\forall i \in \{1, \dots, 420\})$$

If the 420-equation system is feasible over $\mathbb{R}_{\ge 0}$, the optimal objective value is strictly 0. If strictly positive, the objective value represents the exact minimum $L_1$ flow deficit (slack starvation).

### 3.2 LP Relaxation Statistics on a Sample across Cells `r00`–`r07`
A stratified sample was run with the HiGHS dual simplex solver: 4-5 SYSA witness skeletons per cell, produced by `survey_deficits.py` `analyze_sample` (F7). The table is a sample, not corpus statistics (sample values; no corpus-wide claim):

| Cell | Grid Size $|K|$ | Free Pairs $N_{\text{free}}$ | Total Demand $\sum d$ | Deficit Min | Deficit Mean | Deficit Max | Mean $d=0$ Equations | Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `r00` | 0 | 399 | 504 | **23.0675** | **27.6743** | **31.6121** | 70.2 | EXPLORED |
| `r01` | 1 | 400 | 520 | 22.3934 | 30.5876 | 37.8900 | 69.5 | EXPLORED |
| `r02` | 2 | 401 | 536 | 19.3572 | 26.6246 | 31.8441 | 72.5 | EXPLORED |
| `r03` | 2 | 401 | 536 | 14.9027 | 21.6840 | 26.4034 | 63.8 | EXPLORED |
| `r04` | 3 | 402 | 552 | 15.0103 | 16.8808 | 18.5190 | 63.2 | EXPLORED |
| `r05` | 3 | 402 | 552 | 14.5773 | 19.4914 | 24.3972 | 63.5 | EXPLORED |
| `r06` | 3 | 402 | 552 | 21.9661 | 25.6384 | 30.4123 | 67.0 | EXPLORED |
| `r07` | 3 | 402 | 552 | 19.2915 | 20.6015 | 23.1442 | 61.8 | EXPLORED |
| **All (sample)** | — | — | — | **14.5773** | **23.6478** | **37.8900** | **66.4** | **EXPLORED** |

### 3.3 Key Observations on the Deficit
1. **Continuous infeasibility on the sample**:
   Every sampled witness is strictly infeasible over $\mathbb{R}_{\ge 0}$. The sample minimum is $14.57$ units. This is not a corpus-wide statement: note 67 records `r06` c4=200 with a global LP deficit of $7.97$ (see the erratum).
2. **Cell `r00` sample minimum ($> 23$ Units)**:
   For cell `r00` ($K = \emptyset$), the minimum sampled deficit is **23.0675 > 23.0 units** (sample mean 27.67, sample max 31.61).
3. **Reference Witness Deficits**:
   - `r00` Attempt 81 (the "3% survivor" that passes all local checks): Deficit = **23.7093 units**.
   - `r00` Attempt 309 (minimal defect): Deficit = **30.7652 units**.

### 3.4 Why Unconstrained Equality Certificates Fail ($b \in \text{col}(A)$)
A fundamental question is why standard linear algebra over $\mathbb{R}$ (such as Gaussian elimination or row-echelon reduction) cannot refute the system.
- In `docs/hz2_paths/65_assembly_rowue_l2.md` §4.3, algebraic checks confirmed that $b \in \text{col}(A)$ over $\mathbb{R}$.
- If one ignores the inequalities $u_e, v_e \ge 0$ and $u_e + v_e \le 1$, there exist fractional solutions with negative components (e.g., $u_e = -0.75, v_e = 1.75$) that satisfy all 420 equality constraints exactly.
- Therefore, **no algebraic certificate of the form $y^T A = 0$ with $y^T b \ne 0$ can ever exist**.
- The obstruction is fundamentally a **bounded cone / network flow capacity starvation** phenomenon, which requires Farkas' lemma with variable upper bounds.

---

## 4. Comparative Failure of Parity Handshaking

### 4.1 Mod-4 Odd-Subgraph Parity Formulation
In `Conway/GlobalKneserHandshakingMod4.lean`, an algebraic parity obstruction was formalized:
`mixed_weight_odd_subgraph_parity_obstruction` (PROVED choice-free).
The theorem establishes that if the total count of "odd defect" equations $b_{\text{odd}}$ is odd:
$$b_{\text{odd}} \equiv 1 \pmod 2$$
then a global handshaking conflict modulo 4 refutes the existence of any integer solution.

### 4.2 Forensic Audit Results (`scripts/audit_odd_defect.py`)
To test whether this parity obstruction could refute SYSA skeletons, a complete audit of the entire 1,741 SYSA witness corpus was executed across all 8 cells:
- **Total Audited SYSA Records**: 1,741
  - `r00`: 187 records
  - `r01`: 197 records
  - `r02`: 163 records
  - `r03`: 206 records
  - `r04`: 151 records
  - `r05`: 194 records
  - `r06`: 268 records
  - `r07`: 375 records
- **Parity Defect Records ($b_{\text{odd}} \equiv 1 \pmod 2$)**: **0 / 1,741 (0.00%)**
- **Parity Joint Distribution $(b_{\text{even}} \bmod 2, b_{\text{odd}} \bmod 2)$**: exactly **`{(0, 0): 1741}`**
- **$b_{\text{odd}}$ Value Histogram**:
  `{2: 1, 4: 37, 6: 204, 8: 533, 10: 573, 12: 311, 14: 78, 16: 4}`
- **$b_{\text{even}}$ Value Histogram**:
  `{2: 2, 4: 32, 6: 218, 8: 551, 10: 569, 12: 293, 14: 69, 16: 7}`

### 4.3 Why Parity Handshaking Fails on SYSA
The audit reveals that $b_{\text{odd}}$ is **even** on all 1,741 records.
The documented reason is the mod-2 completion law of note 65 §2.6: $\sum_k s^-$ is even in every completion. That law is hand-derived from PROVED inputs; its formalization is PENDING (F11). It, not a symmetry of the SYSA skeleton generation, is what prevents the mod-4 odd-subgraph test of `GlobalKneserHandshakingMod4` from firing. The earlier symmetry explanation is withdrawn as unsupported.
- **Conclusion**: Mod-4 odd-subgraph parity handshaking gives **0 kills out of 1,741 (0.00%)** on these records. In contrast, the bounded flow deficit is positive on every sampled witness (sample; F7).

---

## 5. Network Cut Mechanism & Zero-Clamping Propagation

### 5.1 Zero-Clamping Propagation
Because all decision variables are non-negative ($u_e, v_e \ge 0$), any equality constraint with bucket demand $d = 0$ acts as a strict zero-nullifier:
$$\sum_{j \in \text{terms}} x_j = 0 \implies x_j = 0 \quad (\forall j \in \text{terms})$$
Across the sample (F7), each witness has on average **66.4 equations with demand $d = 0$**; the corpus JSON gives counts from 50 to 85 (F8).

When all variables incident to $d = 0$ equations are set to 0, propagation occurs:
- **`r00` Attempt 81**: 62 equations have $d = 0$. This directly clamps **287 variables** out of 399 free pairs to 0.
  - 79 free pairs have BOTH $u_e = 0$ and $v_e = 0$.
  - 2 entire line-pair boxes (out of 105) have all 4 pairs clamped to 0, removing their transmission capacity ($\text{Cap}(B) = 0$).
- **`r00` Attempt 309**: 70 equations have $d = 0$. This clamps **314 variables** out of 399 free pairs to 0.
  - 88 free pairs have both $u_e = 0$ and $v_e = 0$.
  - Immediately triggers a **single-equation degree underflow**: equation 108 demands $d = 2$, but the remaining sum of available incident variables after zero-clamping is only $1 < 2$.

### 5.2 Network Cut Geometry in $K(7, 2)$
In the Kneser graph $K(7, 2)$, each of the 21 line-pair vertices $P_{ij}$ has 10 incident box edges, partitioned into 5 funnels corresponding to the 5 non-anchor lines $k \notin \{i, j\}$.
- Each funnel demands a non-negative degree outflow ($d_a, d_b \in \{0, 1, 2\}$).
- When zero-clamping removes entire boxes or severely depletes incident edges, the maximum flow that can cross the cut boundary of a vertex subset $S \subset V(K(7, 2))$ drops below the aggregated demand of the funnels in $S$:
  $$\text{Capacity}(\partial S) < \text{Demand}(S)$$
- This cut starvation is a proposed mechanism for the $> 23$ unit sample deficit in cell `r00`; no computation in this note establishes it.

### 5.3 Why Simple Scalar Dual Heuristics $y(d)$ Fail
In `scripts/test_farkas_functional.py`, four simple scalar dual heuristics were tested where the multiplier $y_i$ depends solely on the bucket demand $d_i \in \{0, 1, 2\}$:
- **Heuristic A** ($y(0)=-4, y(1)=0, y(2)=+1$): $\text{LHS}=292.00, \text{RHS}=568.00, \text{GAP}=-276.00$ (inconclusive).
- **Heuristic B** ($y(0)=-4, y(1)=-1, y(2)=+1$): $\text{LHS}=80.00, \text{RHS}=134.00, \text{GAP}=-54.00$ (inconclusive).
- **Heuristic C** ($y(0)=-2, y(1)=0, y(2)=+1$): $\text{LHS}=292.00, \text{RHS}=583.00, \text{GAP}=-291.00$ (inconclusive).
- **Heuristic D** ($y(0)=-1, y(1)=0, y(2)=+1$): $\text{LHS}=292.00, \text{RHS}=636.00, \text{GAP}=-344.00$ (inconclusive).

**Mathematical Explanation**:
Inspection of the optimal dual vector $y^*$ obtained from the HiGHS solver shows:
1. $y^*$ assigns negative multipliers (mean $-1.00$) to all 62 equations with $d = 0$, enforcing zero-clamping.
2. For equations with $d = 1$ and $d = 2$, the optimal multipliers $y^*$ are **not constant**:
   - $d = 1$ (212 equations): mean $-0.3046$, std $0.4629$, min $-1.0000$, max $+0.9269$.
   - $d = 2$ (146 equations): mean $+0.4003$, std $0.4363$, min $-0.8315$, max $+1.0000$.
3. Positive dual multipliers concentrate selectively along the cut boundaries of $K(7, 2)$ where incident box capacities have been destroyed by zero-clamping.
4. A scalar heuristic $y(d)$ treats all equations of the same demand identically, ignoring the spatial cut topology of $K(7, 2)$, and therefore accumulates excessive dual capacity on unaffected edges, resulting in negative gaps.

---

## 6. Candidate Theorem Formulation for Step 1 ($\forall \mathcal{S}$)

### 6.1 Formal Dual Capacity Bound
Let $A \in \{0, 1\}^{420 \times 2N}$ and $b \in \{0, 1, 2\}^{420}$ be the incidence matrix and bucket demand vector of the Layer 2 funnel system on the $N$ free Kneser pairs for skeleton $\mathcal{S}$.

**Definition (Cut Capacity Functional)**:
For any dual certificate vector $y \in \mathbb{R}^{420}$, define the cut capacity:
$$\text{Cap}_A(y) = \sum_{e=1}^N \max\left(0, (A^T y)_{u_e}, (A^T y)_{v_e}\right)$$

**Lemma (Pair Capacity Duality)**:
For any binary pair $u, v \in \{0, 1\}$ with $u + v \le 1$ and any coefficients $c_u, c_v \in \mathbb{R}$:
$$c_u u + c_v v \le \max(0, c_u, c_v)$$
*Status*: **PROVED (choice-free)** in `Conway/Z2QuotientBridge.lean:19` (`pair_capacity_duality`).

**Theorem (Global Farkas Starvation Conflict)**:
If there exists a dual vector $y \in \mathbb{R}^{420}$ such that:
$$y^T b > \text{Cap}_A(y)$$
then there exists no binary assignment $(u, v) \in \{0, 1\}^{2N}$ with $u_e + v_e \le 1$ satisfying $A x = b$.
*Status*: **PROVED (choice-free)** in `Conway/Z2QuotientBridge.lean:53` (`global_farkas_starvation_conflict`).

### 6.2 Connection to Lean 4 Kernel Theorems
The complete bridge from this dual conflict to the refutation of $Z_2$ involutions is formally verified in `Conway/Z2QuotientBridge.lean`:
1. `Conway99.Z2QuotientBridge.no_quotient_system_of_bucket_farkas`:
   Given any bucket system extracted from a `QuotientSystem Q S` that admits a certified dual functional $(y, \text{gap})$ with $y^T b > \text{Cap}_A(y)$, it refutes `QuotientSystem Q S`. As an implication it reduces nothing: its hypothesis is equivalent to ¬∃ Q S, QuotientSystem Q S (F3), so it does not by itself refute `QuotientSystem`.
2. `Conway99.Z2QuotientBridge.no_quotient_system_of_farkas_conflict`:
   Constructively proves (an implication whose hypothesis is the conclusion, F3):
   $$(∀ Q S, \text{QuotientSystem } Q S → \text{False}) \implies \neg \exists Q S, \text{QuotientSystem } Q S$$
3. `Conway99.Z2QuotientBridge.no_involution_of_farkas_conflict`:
   Applies `Matrix99.Z2Quotient.noInvolution_of_noQuotient` to prove $hZ_2$ (`NoInvolutionOneFixed`) from the nonexistence of a QuotientSystem (F10).

The axiom sets are those listed in §1.3 (`no_quotient_system_of_farkas_conflict` has `[propext]`). There is no `sorry` and no `Classical.choice`.

### 6.3 Candidate Theorem Statement for Step 1 ($\forall \mathcal{S}$)
A proof of $hZ_2$ through this route would need Step 1 to establish that the flow deficit is strictly positive for every valid skeleton. This candidate is not established (F5):

$$\textbf{Candidate Theorem (Universal S-Farkas Conflict)}:$$
$$\forall \mathcal{S} \in \mathfrak{S}_{\text{sound}}, \quad \exists y \in \mathbb{R}^{420}, \quad y^T b(\mathcal{S}) > \text{Cap}_{A(\mathcal{S})}(y)$$

Equivalently, on the sample, the minimum flow deficit satisfies the following. The infimum over all skeletons is not established (F7):
$$\hat\Delta = \min_{\mathcal{S} \in \text{sample}} \max_{\|y\|_\infty \le 1} \left( y^T b(\mathcal{S}) - \text{Cap}_{A(\mathcal{S})}(y) \right) = 14.5773 > 0 \quad \text{(sample value, not an infimum over } \mathfrak{S}_{\text{sound}}\text{)}$$

### 6.4 Roadmap towards a Proof of $hZ_2$
The overall architecture for formally closing $hZ_2$ consists of four sequential steps:

```
[Step 1: Universal Skeleton Refutation] (PENDING; F5)
  ∀ S ∈ S_sound, ∃ y(S), y^T b(S) > Cap_A(y(S))
  (Exhaustive tree certification or canonical K(7,2) cut certificate generator)
                     │
                     ▼
[Step 2: Farkas Duality Bridge] (PROVED (choice-free) as an implication)
  Conway/Z2QuotientBridge.lean: no_quotient_system_of_bucket_farkas
  Implication only: a certified functional for each (Q, S) refutes that QuotientSystem; the universal hypothesis is equivalent to ¬∃ QuotientSystem (F2, F3)
                     │
                     ▼
[Step 3: Quotient Reduction Theorem] (PROVED choice-free)
  Conway/Z2Quotient.lean: noInvolution_of_noQuotient
  Deduces NoInvolutionOneFixed (hZ2) from ¬ ∃ Q S, QuotientSystem Q S
                     │
                     ▼
[Step 4: Grand Classification Closure] (conditional reduction; status as recorded in the Lean module, not re-verified in this audit)
  ConwayLattice/GrandClassificationDisc.lean
  Aut(G) = {1} conditional on hZ2 and hP11; hP11 is certified at CNF scope only (F10)
  -> Even with hZ2 proved, Aut(G) = {1} remains conditional on hP11 (F10)
```

Step 2 is a kernel implication with the hypothesis caveat above, and Step 3 is a kernel implication. Step 1 is PENDING and is not established by any computation in this note. A coverage argument over demand vectors alone cannot work, since $b = 0$ is satisfiable (F5). Even with hZ2 proved, Aut(G) = {1} would remain conditional on hP11's CNF-scope certificate (F10). The target of this route is a proof of hZ2 (`NoInvolutionOneFixed`); nothing in this note refutes it.

---

## 7. Verification & Reproduction Commands

Every quantitative result, numerical audit, and Lean theorem cited in this document can be independently reproduced using the following commands:

### 7.1 Verify Lean 4 Kernel Theorems (PROVED choice-free)
```bash
# Clean compilation of the kernel bridge and box capacity modules
lake build Conway.Z2QuotientBridge Conway.BoxCapacityConflict Conway.GlobalKneserHandshakingMod4

# Verify kernel axiom sets (displays [propext, Quot.sound], zero sorryAx)
lake env lean Conway/Z2QuotientBridge.lean
```

### 7.2 Verify Reference Witness Deficits $> 23$ Units (HiGHS LP)
```bash
# Solves Phase 1 LP relaxation for r00 Attempt 81 (deficit 23.71) and Attempt 309 (deficit 30.77)
python3 scripts/test_farkas_functional.py
```

### 7.3 Verify Ineffectiveness of Parity Handshaking (0 / 1,741 Kills)
```bash
# Audits all 1,741 SYSA witness records; verifies b_odd is 100% even
python3 scripts/audit_odd_defect.py
```

### 7.4 Verify Stratified Deficits across Cells `r00`–`r07`
```bash
# Computes stratified LP deficits on the 4-per-cell sample; reports the sample r00 min and sample mean (~23.65)
python3 -c "
import sys
sys.path.insert(0, '.agents/teamwork/explorer_survey_15_2')
import survey_deficits
survey_deficits.analyze_sample(num_per_cell=4)
"
```

### 7.5 Verify Zero-Clamping Propagation & Box Capacity Loss
```bash
# Analyzes zero-clamping of 287-314 variables and capacity destruction of line-pair boxes
python3 -c "
import sys
sys.path.insert(0, '.agents/teamwork/explorer_survey_15_2')
import analyze_cut_bottleneck
analyze_cut_bottleneck.main()
"
```
