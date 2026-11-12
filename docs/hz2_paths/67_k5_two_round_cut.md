# Note 67: Two-Round K5 Bound Propagation and Integer Farkas Certificates for Hypothesis hZ2

**Date**: 2026-11-08  
**Author**: Conway-99 Teamwork Formalization Cluster  
**Working Directory**: `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`  
**Epistemological Status**: Strict four-state taxonomy (`PROVED (choice-free)`, `COMPILED`, `EXPLORED`, `PENDING`) per `AGENTS.md` and `GEMINI.md`.  
**Associated Deliverables**:
- Lean 4 kernel module: `Conway/Z2K5Propagator.lean` (the duality lemmas are PROVED choice-free, axioms `[propext, Quot.sound]`; the bucket-Farkas theorems are PROVED (choice-free) as an implication, `[propext, Quot.sound]`; hypothesis equivalent to ¬∃ QuotientSystem, reduces nothing (F3))
- Master bridge connection: `Conway/Z2QuotientBridge.lean` (PROVED (choice-free) as an implication, `[propext, Quot.sound]`; hypothesis equivalent to ¬∃ QuotientSystem, reduces nothing (F3))
- Production test suite: `tests/test_k5_bound_propagator.py` (EXPLORED, F13)
- Corpus audit script: `scripts/audit_k5_corpus.py` (EXPLORED)

---

## Audit erratum (2026-11-11)

Audited against `scratch/audit_20261111/AUDIT_FACTS.md` (facts F1-F13). The corrections below are applied in place in the sections named. Where this erratum and the original text disagree, this erratum governs.

- **Item 1 (F10).** hZ2 is to be proved, not refuted. Only the implication "no QuotientSystem implies hZ2" is proved; its converse is PENDING (§1.1).
- **Item 2 (F1, F4).** No Lean theorem derives the 420 bucket equations from `QuotientSystem`. `ExtractSys.h_rows` holds by the definition of `sysB`, and its hypothesis is unused. The statement that `Z2QuotientBridge.lean` expands the condition into a 420-equation system derived from `QuotientSystem` is false (§1.1).
- **Item 3 (F8).** Only the 1,520 round-1 records carry a global integer vector. Rounds 2-6 gaps are local, and round-99 gaps are rounded float LP deficits. The 3 gap-0 records are refuted only by float LP. The claim that every single-orbit infeasibility yields $y \in \{-1,+1\}^{10}$ is contradicted by these records. Exact-arithmetic and zero-floating-point statements hold only for round-1 records (§1.1 items 4 and 5, §3.2, §4.3, §7.3). The note has no §4.4; the closing paragraph of §4.3 is the one meant.
- **Item 4 (F8).** Zero-funnel counts in the JSON range from 50 to 85, not 55 to 74 (§2.2).
- **Item 5 (F6).** Pair 173 is indexed as pair 190 in the Lean module (`witness_r00_81_pair_190_cap` gives capacity 2; `witness_r00_81_pair_173_cap` gives capacity 0) (§4.3).
- **Item 6 (F4, F5).** No Lean formalization of round-2 sequential elimination or of combinations of neighbour duals exists. Both are PENDING (§7.2).
- **Item 7 (F3, F13).** The bucket-Farkas theorems are PROVED (choice-free) as implications. Their hypotheses are equivalent to ¬∃ QuotientSystem, so they reduce nothing. The two pytest checks are EXPLORED, not COMPILED (§1.2 and deliverables).
- **Item 8 (F3).** §5.4: the axiom sets stated there are as recorded, but these theorems are implications that reduce nothing.
- **Item 9 (F9).** All corpus figures are EXPLORED. Their scope is stated after §1.1.
- **Item 10 (F5).** A decision tree over demand vectors alone cannot close Step 1 (§7.1).

---

## 1. Executive Summary & Four-State Status Table

### 1.1 Executive Summary

In the investigation of Conway's 99-graph problem, certifying the uniqueness of the trivial automorphism group $\mathrm{Aut}(G) = \{1\}$ requires proving hypothesis $hZ_2$ (`NoInvolutionOneFixed`): the non-existence of an involution $t \in \mathrm{Aut}(G)$ with exactly one fixed point. hZ2 is to be proved, not refuted (F10). By the structural reduction formalized in `Conway/Z2Quotient.lean`, the implication "no quotient system `QuotientSystem Q S` on the 42 orbits of far vertices under $t$ implies hZ2" is proved (`noInvolution_of_noQuotient`, axioms `[propext, Quot.sound]`); the converse is PENDING (F10). The 420-equation bucket system in `Conway/Z2QuotientBridge.lean` is a modelling layer for that condition, and no Lean theorem derives it from `QuotientSystem` (F1, F4). It is a system of 420 linear bucket equations over at least 399 free Kneser variable pairs $(u_e, v_e)$ satisfying mutual non-overlap constraints $u_e + v_e \le 1$.

This note establishes the mathematical theory, empirical validation, and Lean 4 formalization of the **Two-Round $K_5$ Bound Propagation Method**:
1. **Topological Localization**: The 420-equation global system partitions naturally into **42 disjoint single-orbit subsystems of 10 equations each**. For each orbit $o$, its 10 degree equations constrain exactly 20 incident Kneser pairs (at most 40 binary variables) touching the 5 external lines in the Kneser graph $K(7, 2)$, which form the vertices of a complete graph $K_5$.
2. **Round 1 Zero-Funnel Clamping**: Because all variables are non-negative ($u_e, v_e \ge 0$), any bucket equation with demand $b_i = 0$ strictly forces all incident variables to 0. Clamping these dead variables directly refutes 3 out of the 6 fifty-pass survivors (`r00 att 81`, `r07 att 126`, and `r07 att 214`) in isolation, each yielding a local deficit of $2.00$. Across the full 1,741 SYSA corpus, Round 1 eliminates **1,520 witnesses (87.31%)**.
3. **Round 2 Virtual Zero-Funnel Propagation**: For survivors where each of the 42 orbits remains locally feasible in Round 1, solving the local 10-equation LP for each variable $x_j$ across neighboring orbits computes a valid upper bound $U_{\max}(x_j) \le \max_{S_{\text{local}}} x_j$. Variables with $U_{\max}(x_j) = 0$ (Virtual Zero-Funnels) are clamped to 0. This second round of propagation refutes the remaining 3 fifty-pass survivors (`r04 att 145`, `r07 att 108`, and `r07 att 198`), eliminating **100% (6 / 6) of fifty-pass survivors in $\le 2$ rounds** (3 in Round 1, 3 in Round 2). Across the full 1,741 SYSA corpus, Round 2 eliminates an additional **203 witnesses (11.66%)**, bringing cumulative $\le 2$-round elimination to **1,723 / 1,741 (98.97%)**.
4. **Higher Rounds and Global LP Fallback**: Exactly **10 witnesses (0.57%)** require higher local propagation rounds (Rounds 3 to 6) to expose an isolated $K_5$ infeasibility. Exactly **8 witnesses (0.46%)** reach a local fixpoint with all 42 orbits feasible and require the monolithic global 420-equation LP fallback to be refuted. Gap values (F8): only the 1,520 round-1 records carry a global integer vector, with gaps $\{2: 1219, 4: 274, 3: 19, 6: 7, 8: 1\}$. Rounds 2-6 gaps are local, and round-99 gaps are rounded float LP deficits. The 3 gap-0 records (cells r01, r06, r07) are refuted only by float LP. The raw `gap` field of the JSON does give 1,720 records with gap at least 2 and 21 below 2, but for the 221 records outside round 1 that field is a local or float quantity, not a global certificate.
5. **Sparse Integer Dual Embedding into $\mathbb{Z}^{420}$**: In the worked round-1 example (`r00 att 81`), the local integer dual multiplier vector is $y_{O^*} \in \{-1, +1\}^{10}$; the claim that every single-orbit infeasibility produces such a vector is contradicted by the corpus records (F8). Because each variable appears in at most 2 equations in any orbit subsystem (column sum $\le 2$), assigning weight $-2$ to all global zero-funnels ($b_i = 0$) cancels all positive dual gradients on dead variables without affecting the objective ($(-2) \times 0 = 0$). This yields an exact integer dual vector $Y \in \mathbb{Z}^{420}$ with $LHS = 4, RHS = 2$, and $GAP = +2 > 0$, certifying refutation of that round-1 instance in exact arithmetic. Exactness does not extend to the later-round records (F8).
6. **Lean 4 Formalization Architecture**: Formalized in `Conway/Z2K5Propagator.lean`, extending Farkas duality to signed integer multipliers via `pairCapZ`, formalizing the sparse embedding `embedDual`, and connecting to `no_involution_of_farkas_conflict` in `Conway/Z2QuotientBridge.lean` under axioms strictly subset of `[propext, Quot.sound]`.

**Scope of corpus figures (F9).** All corpus figures in notes 66-68 that this note cites come from random SYSA skeleton samples of the Python model (`scripts/audit_odd_defect.py`, cells r00-r07), conditional on hypothesis (b) of cross34 (note 65 preamble). The scripts import code from `~/conway_scratch` (finalw_p65, theo_p62, exhaust_p64, cross_p57), which is outside the repository. Status: EXPLORED. They re-measure the Layer-2 wall already recorded in note 65 §3. The Python model fixes $u = v = 1$ on the partner pairs, whereas in Lean `ExtractSys` a partner pair has $u = v = 0$, so the two systems differ there.

### 1.2 Strict Four-State Status Table

All claims in this note are strictly classified under the four-state epistemological taxonomy defined in `AGENTS.md` §2 and `GEMINI.md`:

| Component / Result | Mathematical Definition / Scope | Operational State | Verification Artifact & Axioms |
| :--- | :--- | :---: | :--- |
| `pairCapZ`, `intMax` | Constructive integer pair dual capacity without classical axioms | **`PROVED (choice-free)`** | `Conway/Z2K5Propagator.lean:40-44`, axioms `[propext, Quot.sound]` |
| `pair_capacity_duality_int` | $c_u u + c_v v \le \text{pairCapZ}(c_u, c_v)$ for $u + v \le 1, u, v \in \{0, 1\}$ | **`PROVED (choice-free)`** | `Conway/Z2K5Propagator.lean:78`, axioms `[propext, Quot.sound]` |
| `global_pair_duality_int` | $\sum_{e < n} (c_u u_e + c_v v_e) \le \sum_{e < n} \text{pairCapZ}(c_u(e), c_v(e))$ | **`PROVED (choice-free)`** | `Conway/Z2K5Propagator.lean:114`, axioms `[propext, Quot.sound]` |
| `global_farkas_integer_conflict` | Total dual demand $> \sum \text{pairCapZ} \implies \text{unsat}$ | **`PROVED (choice-free)`** | `Conway/Z2K5Propagator.lean:129`, axioms `[propext, Quot.sound]` |
| `embedDual` Properties | Sound algebraic partition: $-2$ on $b=0$, local dual on $O^*$, 0 on external; unfolding lemmas about the definition only | **`PROVED (choice-free)`** | `Conway/Z2K5Propagator.lean:179-216`, axioms `[propext, Quot.sound]` |
| `no_quotient_system_of_integer_bucket_farkas` | Integer Farkas certificate refutes `QuotientSystem Q S` | `PROVED (choice-free)` as an implication, `[propext, Quot.sound]`; hypothesis equivalent to ¬∃ QuotientSystem, reduces nothing (F3) | `Conway/Z2K5Propagator.lean:233`, axioms `[propext, Quot.sound]` |
| `no_involution_of_integer_bucket_farkas` | Integer Farkas certificate refutes $Z_2$ involution ($hZ_2$) | `PROVED (choice-free)` as an implication, `[propext, Quot.sound]`; hypothesis equivalent to ¬∃ QuotientSystem, reduces nothing (F3) | `Conway/Z2K5Propagator.lean:249`, axioms `[propext, Quot.sound]` |
| Single-Pair Duality (`pair_capacity_duality`) | Real/Nat non-negative pair capacity inequality | **`PROVED (choice-free)`** | `Conway/Z2QuotientBridge.lean:16`, axioms `[propext, Quot.sound]` |
| `no_involution_of_farkas_conflict` | Farkas conflict refutes `NoInvolutionOneFixed` | `PROVED (choice-free)` as an implication, `[propext, Quot.sound]`; hypothesis equivalent to ¬∃ QuotientSystem, reduces nothing (F3) | `Conway/Z2QuotientBridge.lean:77`, axioms `[propext, Quot.sound]` |
| Exact Dual Checker (`exact_farkas_check`) | Integer dual evaluation ($LHS=4, RHS=2, GAP=+2$) | **`EXPLORED`** | `tests/test_k5_bound_propagator.py:test_exact_integer_dual_certificate_r00_81` |
| Local $K_5$ Column-Sum Bound ($\le 2$) | Matrix verification that every variable touches $\le 2$ equations | **`EXPLORED`** | `tests/test_k5_bound_propagator.py:test_k5_column_sum_property` |
| 6 Fifty-Pass Survivors Triage | 100% (6/6) fifty-pass survivors refuted in $\le 2$ rounds (3 in R1, 3 in R2) | **`EXPLORED`** | `scratch/test_six_survivors_k5.py`, log traces |
| 1,741 SYSA Corpus Sweep | 1,723 / 1,741 (98.97%) killed in $\le 2$ rounds; 10 in R3-6; 8 via global LP; 0 survivors | **`EXPLORED`** | `scripts/audit_k5_corpus.py`, `scratch/sysa_k5_corpus_results.json` |
| Universal Step 1 ($\forall \mathcal{S}$) Closure | Kernel certification over all sound skeletons | **`PENDING`** | Final mathematical milestone for unconditional $hZ_2$ |

---

## 2. Mathematical Mechanism of Local K5 Degree Systems

### 2.1 The Combinatorial Isomorphism to $K_5$

Let $G$ be a hypothetical Conway 99-graph ($srg(99, 14, 1, 2)$). Suppose $G$ admits an involution $t \in \mathrm{Aut}(G)$ with exactly one fixed point $a \in V(G)$. As established in `Conway/Z2Block.lean`, the vertex set $V(G)$ partitions into:
- The fixed vertex $\{a\}$ ($1$ vertex).
- The neighborhood $N(a)$ ($14$ vertices), partitioned into $7$ edges $\{x_i, t(x_i)\}$ swapped by $t$.
- The second subconstituent $\Delta(a)$ ($84$ vertices), partitioned into $42$ orbits of size 2 under $t$.

The 42 orbits correspond bijectively to the 21 line pairs $P_{ij} = \{i, j\}$ ($0 \le i < j \le 6$) of the Kneser graph $K(7, 2)$ over the 7 lines $\{0, \dots, 6\}$ of the Fano plane $\mathrm{PG}(2, 2)$, with each line pair containing an even orbit $2p$ and an odd orbit $2p+1$.

For any fixed orbit $o \in P_{ij}$:
1. The 7 lines partition into 2 *internal lines* $\{i, j\}$ and 5 *external lines*:
   $$\mathcal{L}_{\text{ext}}(o) = \{0, 1, 2, 3, 4, 5, 6\} \setminus \{i, j\}.$$
   These 5 external lines correspond to the 5 vertices of a complete graph $K_5$.
2. The Kneser neighbors of $P_{ij}$ in $K(7, 2)$ are precisely the line pairs $P_{kl} = \{k, l\}$ where $\{k, l\} \subset \mathcal{L}_{\text{ext}}(o)$. The number of such pairs is:
   $$\binom{5}{2} = 10.$$
   These 10 line pairs correspond bijectively to the 10 edges of $K_5$.
3. Each external line pair $P_{kl}$ contains 2 orbits (one even, one odd), yielding $2 \times 2 = 4$ Kneser orbit pairs with $P_{ij}$. Thus, for the fixed orbit $o$, there are exactly $10 \times 2 = 20$ incident pairs $e = \{o, w\}$ with $w \in P_{kl}$.
4. Each incident pair $e$ carries two binary variables $u_e, v_e \in \{0, 1\}$ representing the two gauge directions in the quotient system, subject to the mutual non-overlap constraint:
   $$u_e + v_e \le 1.$$
   Thus, the local degree system on orbit $o$ involves at most $20 \times 2 = 40$ binary variables.
5. In each external line $k \in \mathcal{L}_{\text{ext}}(o)$, the $\mu$-double incidence identity enforces 2 linear equations: one for the positive gauge ($+a$) and one for the negative gauge ($-b$). Across the 5 external lines, this yields exactly:
   $$5 \times 2 = 10 \text{ equations.}$$
6. **Incidence Property**: For any incident pair $e = \{o, w\}$ where $w \in P_{kl}$, the endpoint orbit $w$ touches exactly the two lines $k$ and $l$. Consequently, the variables $u_e, v_e$ enter only the equations corresponding to lines $k$ and $l$. Hence, in the local $10 \times 40$ incidence matrix $A_o$, **every column has sum at most 2**:
   $$\sum_{i=0}^9 (A_o)_{i, j} \le 2 \quad \text{for all } j \in \{0, \dots, 39\}.$$

This isomorphism proves that the 10 equations of each orbit form an exact degree-constrained flow network on $K_5$.

### 2.2 Round 1 Zero-Funnel Clamping ($d = 0$)

In the global system of 420 bucket equations $A x = b$, all variables represent edge occupancies and are strictly non-negative:
$$x_j \ge 0 \quad \text{for all } j.$$
If any bucket equation $i$ has demand $b_i = 0$, the equation reads:
$$\sum_{j: A_{i, j} > 0} A_{i, j} x_j = 0.$$
Because $A_{i, j} \in \{0, 1\}$ and $x_j \ge 0$, every variable with $A_{i, j} > 0$ is immediately forced to zero:
$$A_{i, j} > 0 \land b_i = 0 \implies x_j = 0.$$

Such equations are termed **Zero-Funnels**. Across the 1,741 corpus witnesses, each witness has an average of $66.4$ zero-funnels (ranging from 50 to 85 in the JSON (F8)). Clamping all variables incident to zero-funnels to $[0, 0]$ defines the Round 1 alive mask:
$$\text{alive}_1(x_j) = \begin{cases} \text{False} & \text{if } \exists i \text{ such that } b_i = 0 \text{ and } A_{i, j} > 0, \\ \text{True} & \text{otherwise.} \end{cases}$$

On average, Round 1 zero-funnel clamping eliminates between 287 and 314 of the variables globally. When restricted to the 10 equations of an individual orbit $o$, the local feasible polytope is:
$$\mathcal{P}_1(o) = \left\{ (u, v) \in \mathbb{R}_{\ge 0}^{40} \;\middle|\; \begin{aligned} & u_e + v_e \le 1 \quad (\forall e), \\ & u_e = 0 \text{ if } \neg \text{alive}_1(u_e), \quad v_e = 0 \text{ if } \neg \text{alive}_1(v_e), \\ & A_o x = b_o \end{aligned} \right\}.$$

Solving the Phase 1 linear program on $\mathcal{P}_1(o)$ for each of the 42 orbits determines whether any orbit is infeasible in isolation. If $\min \sum s_i > 0$, orbit $o$ cannot satisfy its degree equations, immediately refuting the global quotient system.

### 2.3 Round 2 Virtual Zero-Funnel Propagation

For instances where every single orbit admits a local solution in Round 1 (i.e. $\mathcal{P}_1(o) \neq \emptyset$ for all $o \in \{0, \dots, 41\}$), variables may still be forced to zero by the joint degree constraints of their endpoints.

Let $S_{\text{global}}$ denote the feasible set of the full 420-equation system, and let $S_{\text{local}}(o)$ denote the feasible set of orbit $o$'s 10-equation system. Since $S_{\text{local}}(o)$ imposes only a subset of the global equations, it is a valid relaxation:
$$S_{\text{global}} \subseteq S_{\text{local}}(o) \quad \text{for all } o \in \{0, \dots, 41\}.$$
Consequently, for any variable $x_j$ incident to orbit $o$:
$$x_j^* \le \max_{x \in S_{\text{global}}} x_j \le \max_{x \in S_{\text{local}}(o)} x_j =: U_{\max}(x_j; o).$$

If solving the local LP $\max x_j$ subject to $x \in \mathcal{P}_1(o)$ yields:
$$U_{\max}(x_j; o) = 0,$$
then in any globally feasible assignment, $x_j^* \le 0$. Since $x_j^* \ge 0$, we have $x_j^* = 0$ identically. Such variables are termed **Virtual Zero-Funnels**.

In Round 2:
1. For every orbit $o \in \{0, \dots, 41\}$ and every alive variable $x_j$ incident to $o$, solve the 10-equation LP $\max x_j$.
2. Any variable with $U_{\max}(x_j) = 0$ is added to the virtual zero set $\mathcal{V}_{\text{zero}}$.
3. The Round 2 alive mask is defined as:
   $$\text{alive}_2(x_j) = \text{alive}_1(x_j) \land (x_j \notin \mathcal{V}_{\text{zero}}).$$
4. Clamping all variables in $\mathcal{V}_{\text{zero}}$ to 0 reduces the degree capacities of neighboring orbits. Re-solving the 42 single-orbit Phase 1 LPs under $\text{alive}_2$ detects new degree starvation conflicts.

---

## 3. Empirical Triage Table: 6 Fifty-Pass Survivors & 1,741 SYSA Corpus

### 3.1 Triage Table for the 6 Fifty-Pass Survivors

The 6 fifty-pass survivors represent the most resilient Level-1 skeletons discovered during extensive randomized search across cells `r00` through `r07`. Under 2-round $K_5$ bound propagation, **100% of these survivors are refuted**:

| Survivor | Cell $r$ | Seed | Attempt | Zero-Funnels ($b=0$) | Round 1 Outcome & Deficit | Virtual Zeros Discovered | Round 2 Outcome & Deficit | Termination Round |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `r00 att 81` | 0 | 7902 | 81 | 62 | **KILLED** (Orbit 24, def = 2.00) | 62 | 6 orbits infeasible (def 2.0–4.0) | **Round 1** |
| `r04 att 145` | 4 | 7931 | 145 | 58 | Survived (all 42 feasible) | 61 | **KILLED** (Orbit 16, def = 2.00) | **Round 2** |
| `r07 att 108` | 7 | 7941 | 108 | 55 | Survived (all 42 feasible) | 34 | **KILLED** (Orbit 40, def = 2.00) | **Round 2** |
| `r07 att 126` | 7 | 7941 | 126 | 60 | **KILLED** (Orbit 28, def = 2.00) | 46 | 2 orbits infeasible (def 1.0–2.0) | **Round 1** |
| `r07 att 198` | 7 | 7941 | 198 | 58 | Survived (all 42 feasible) | 49 | **KILLED** (Orbit 7, def = 2.00) | **Round 2** |
| `r07 att 214` | 7 | 7941 | 214 | 59 | **KILLED** (Orbit 12, def = 2.00) | 41 | 1 orbit infeasible (def = 2.00) | **Round 1** |

**Summary**:
- **Round 1 Kills**: 3 / 6 (50.0%)
- **Round 2 Kills**: 3 / 6 (50.0%)
- **Total Kills in $\le 2$ Rounds**: **6 / 6 (100.0%)**

### 3.2 The 1,741 SYSA Witness Corpus Audit

The full witness corpus is defined by `RUNS` in `scripts/audit_odd_defect.py` across cells `r00` through `r07`:
- `r00`: Seed 7902, 187 witnesses
- `r01`: Seed 7921, 197 witnesses
- `r02`: Seed 7912, 163 witnesses
- `r03`: Seed 7923, 206 witnesses
- `r04`: Seed 7931, 151 witnesses
- `r05`: Seed 7934, 194 witnesses
- `r06`: Seed 7952, 268 witnesses
- `r07`: Seed 7941, 375 witnesses
- **Total Corpus Size**: $187 + 197 + 163 + 206 + 151 + 194 + 268 + 375 = \mathbf{1,741}$ witnesses.

#### Corpus-Wide Performance Metrics and Exact Round Distribution:

Across the complete 1,741 SYSA witness corpus across cells `r00` through `r07`:
- **Round 1 Kills (Raw Funnels)**: **1,520 witnesses (87.31%)** are eliminated in Round 1 via isolated single-orbit infeasibility under raw zero-funnel clamping ($b_i = 0$).
- **Round 2 Kills (Virtual Zeros)**: **203 witnesses (11.66%)** survive Round 1 but are eliminated in Round 2 after clamping virtual zero-funnels ($U_{\max} = 0$).
- **Cumulative $\le 2$ Rounds Kills**: **1,723 / 1,741 witnesses (98.97%)** are refuted within at most 2 rounds of local $K_5$ bound propagation.
- **Higher Local Propagation Rounds (Rounds 3 to 6)**: **10 witnesses (0.57%)** require 3 to 6 rounds of virtual zero propagation to expose an isolated single-orbit $K_5$ deficit of $2.00$ with integer gap 2:
  - Round 3: 4 witnesses (`r04 c4=78`, `r04 c4=115`, `r07 c4=178`, `r07 c4=228`)
  - Round 4: 3 witnesses (`r04 c4=95`, `r07 c4=226`, `r07 c4=286`)
  - Round 5: 2 witnesses (`r05 c4=46`, `r06 c4=128`)
  - Round 6: 1 witness (`r01 c4=20`)
- **Global 420-Equation LP Fallback (Round 99)**: **8 witnesses (0.46%)** reach a local propagation fixpoint where all 42 orbits remain locally feasible; these require the monolithic 420-equation Phase 1 LP coupling across all orbits to be refuted:
  - `r01 c4=159` (deficit 26.63)
  - `r04 c4=93` (deficit 20.63)
  - `r05 c4=25` (deficit 23.74)
  - `r05 c4=29` (deficit 22.43)
  - `r06 c4=200` (deficit 7.97)
  - `r07 c4=81` (deficit 29.14)
  - `r07 c4=120` (deficit 24.88)
  - `r07 c4=278` (deficit 16.99)
- **Survivors**: **0 witnesses (0.00%)**. Total refutation rate across all methods is **100.00% (1,741 / 1,741)**. Of these, only the 1,520 round-1 kills carry a global integer certificate; the other 221 rest on float-LP deductions (F8). Status: EXPLORED.

#### Complete Cell-by-Cell Audit Table:

| Cell | Audited | Round 1 | Round 2 | $\le 2$ Rounds (%) | Rounds 3–6 | Global Fallback (R99) | Survivors | Total Kill Rate |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `r00` | 187 | 181 | 6 | 187 (100.00%) | 0 | 0 | 0 | 100.00% |
| `r01` | 197 | 179 | 16 | 195 (98.98%) | 1 (R6) | 1 | 0 | 100.00% |
| `r02` | 163 | 147 | 16 | 163 (100.00%) | 0 | 0 | 0 | 100.00% |
| `r03` | 206 | 179 | 27 | 206 (100.00%) | 0 | 0 | 0 | 100.00% |
| `r04` | 151 | 133 | 14 | 147 (97.35%) | 3 (2 R3, 1 R4) | 1 | 0 | 100.00% |
| `r05` | 194 | 170 | 21 | 191 (98.45%) | 1 (R5) | 2 | 0 | 100.00% |
| `r06` | 268 | 230 | 36 | 266 (99.25%) | 1 (R5) | 1 | 0 | 100.00% |
| `r07` | 375 | 301 | 67 | 368 (98.13%) | 4 (2 R3, 2 R4) | 3 | 0 | 100.00% |
| **Total** | **1,741** | **1,520 (87.31%)** | **203 (11.66%)** | **1,723 (98.97%)** | **10 (0.57%)** | **8 (0.46%)** | **0 (0.00%)** | **100.00%** |

#### Dual Gap Distribution (F8)

Only the 1,520 round-1 records carry a global integer vector $Y \in \mathbb{Z}^{420}$ with gap = global LHS - global RHS. Their gap values, taken from `scratch/sysa_k5_corpus_results.json`, are: `GAP == 2`: 1,219; `GAP == 4`: 274; `GAP == 3`: 19; `GAP == 6`: 7; `GAP == 8`: 1.

For the other records the recorded gap has a different meaning:
- Rounds 2-6: the recorded gap is local, computed on the 10 rows of one orbit with the float-LP virtual-zero deductions excluded. It is not one global integer certificate.
- Round 99: the recorded gap is round(LP deficit), a float quantity with no integer certificate.
- Three records have recorded gap 0 (cells r01, r06, r07). They are refuted only by a float LP.

The earlier distribution over all 1,741 witnesses (`GAP == 2`: 1,373; `GAP == 4`: 307; the 21 witnesses with `GAP < 2.0`) does not match the JSON as described in F8 and is withdrawn.

---

## 4. Sparse Integer Dual Embedding into $\mathbb{Z}^{420}$

### 4.1 Algebraic Construction of the Dual Certificate

When an orbit $o^*$ is found to be infeasible under local bound propagation, the local Phase 1 linear program produces a dual multiplier vector:
$$y_{o^*} \in \{-1, +1\}^{10}.$$
Under $y_{o^*}$, the local equations of orbit $o^*$ satisfy:
$$y_{o^*}^T b_{o^*} = \text{Deficit} + \text{LocalCap}(y_{o^*}).$$
For example, on Orbit 24 of `r00 att 81`, the local demand is $b_{O24} = [2, 2, 1, 1, 0, 1, 1, 2, 1, 1]^T$, and the local dual vector is:
$$y_{O24} = [1, 1, 1, -1, 1, -1, -1, 1, -1, 1]^T \in \{-1, +1\}^{10},$$
giving $y_{O24}^T b_{O24} = 4$.

To construct a valid global Farkas certificate in $\mathbb{Z}^{420}$, we embed $y_{o^*}$ into a global vector $Y \in \mathbb{Z}^{420}$ defined as follows:
$$Y_i = \begin{cases}
-2 & \text{if } b_i = 0 \quad (\text{zero-funnel}), \\
y_{o^*}(i - 10 o^*) & \text{if } 10 o^* \le i < 10 o^* + 10 \text{ and } b_i \neq 0, \\
0 & \text{otherwise.}
\end{cases}$$

### 4.2 Cancellation of Positive Dual Gradients on Dead Variables

In the global system, the dual capacity of pair $e$ is:
$$\text{Cap}_e(Y) = \max(0, c_u(e), c_v(e)), \quad \text{where } c_u(e) = (A^T Y)_{u_e}, \; c_v(e) = (A^T Y)_{v_e}.$$

For any variable $x_j$ ($u_e$ or $v_e$) in the system:
1. **Case 1: $x_j$ is not incident to orbit $o^*$**.  
   Then $(A_{o^*}^T y_{o^*})_j = 0$. The only non-zero entries of $Y$ touching $x_j$ come from zero-funnels ($Y_z = -2$). Hence:
   $$(A^T Y)_j = \sum_{z: b_z = 0} (-2) A_{z, j} \le 0 \implies \max(0, (A^T Y)_j) = 0.$$
2. **Case 2: $x_j$ is incident to orbit $o^*$ and is dead (touches a zero-funnel)**.  
   By the $K_5$ column-sum property established in Section 2.1, $x_j$ appears in at most 2 equations in orbit $o^*$. Since $y_{o^*} \in \{-1, +1\}^{10}$, the local dual contribution to $x_j$ is at most:
   $$(A_{o^*}^T y_{o^*})_j \le 1 + 1 = 2.$$
   Because $x_j$ is dead, it touches at least one zero-funnel equation $z$ where $b_z = 0$. In $Y$, this zero-funnel carries weight $Y_z = -2$. Therefore:
   $$(A^T Y)_j \le (A_{o^*}^T y_{o^*})_j + (-2) \le 2 - 2 = 0.$$
   Consequently, the positive dual gradient on $x_j$ is completely extinguished, yielding $\max(0, (A^T Y)_j) = 0$.
3. **Case 3: $x_j$ is incident to orbit $o^*$ and is alive (touches no zero-funnel)**.  
   Then $(A^T Y)_j = (A_{o^*}^T y_{o^*})_j$, matching the local dual coefficient exactly.

### 4.3 Preservation of the Global Deficit

Now examine the global Left-Hand Side ($LHS$) and Right-Hand Side ($RHS$):
1. **Left-Hand Side (Dual Demand)**:
   $$LHS = Y^T b = \sum_{i=0}^{419} Y_i b_i = \sum_{i \in O^*} Y_i b_i + \sum_{z: b_z = 0} (-2) \cdot 0 + \sum_{\text{other}} 0 \cdot b_i = y_{o^*}^T b_{o^*}.$$
   The negative weights on zero-funnels contribute **exactly 0** because $b_z = 0$. On Orbit 24 of `r00 att 81`:
   $$LHS = 4.$$
2. **Right-Hand Side (Dual Pair Capacity)**:
   By the gradient cancellation proved above, all dead pairs have $c_u \le 0, c_v \le 0$, contributing 0 to capacity. Across the 399 free pairs in `r00 att 81`, **exactly 1 pair** (Pair 173, corresponding to the single surviving alive edge) has positive capacity:
   $$c_u(173) = 2, \quad c_v(173) = 0 \implies \max(0, 2, 0) = 2.$$

Pair numbering differs in the Lean module. `Conway/Z2Canonical12Closure.lean` indexes this pair as 190: `witness_r00_81_pair_190_cap` gives capacity 2 and `witness_r00_81_pair_173_cap` gives capacity 0 (F6). That Lean witness is a Python export of one sampled skeleton, not derived from any `QuotientSystem` (F6).
   All other 398 free pairs contribute 0. Thus:
   $$RHS = \sum_{e=1}^{399} \text{Cap}_e(Y) = 2.$$
3. **The Certified Integer Gap**:
   $$GAP = LHS - RHS = 4 - 2 = \mathbf{+2 > 0}.$$

Because all quantities $Y_i, b_i, A_{i, j}$ are pure integers, this certificate is exact in $\mathbb{Z}^{420}$ and free of floating-point rounding errors for this round-1 instance. It is checkable in the Lean 4 kernel only as the exported witness of F6 (`Conway/Z2Canonical12Closure.lean`), which refutes one sampled bucket system and not every `QuotientSystem`; its re-elaboration on 2026-11-11 stopped at the 2 GiB limit (F6).

---

## 5. Lean 4 Formalization Architecture

The Lean 4 formalization is contained in `Conway/Z2K5Propagator.lean` (279 lines). It directly imports `Conway.Z2QuotientBridge` and builds with zero errors and zero warnings under standard Lean 4 foundations.

### 5.1 Integer Duality Foundations

In `Conway/Z2QuotientBridge.lean`, Farkas duality was proved for non-negative multipliers $y \in \mathbb{N}$. In `Conway/Z2K5Propagator.lean`, this is extended to arbitrary signed integer multipliers $y \in \mathbb{Z}$:

```lean
/-- Constructive maximum of two integers in Lean 4 core without Classical axioms. -/
def intMax (a b : Int) : Int := if a ≤ b then b else a

/-- Dual capacity bound for a single binary pair (u, v) with u + v ≤ 1
    under arbitrary integer coefficients cu, cv : Int. -/
def pairCapZ (cu cv : Int) : Int := intMax 0 (intMax cu cv)
```

The core inequality is formalized and proved constructively:
```lean
theorem pair_capacity_duality_int (u v : Nat) (cu cv : Int) (h_bin : u + v ≤ 1) :
    cu * (u : Int) + cv * (v : Int) ≤ pairCapZ cu cv
```
**Proof Method**: Complete case analysis on binary values $u, v \in \{0, 1\}$ with $u + v \le 1$ using `cases` and `omega`. Depends strictly on axioms `[propext, Quot.sound]`.

The global summation bound is proved by induction on $n$:
```lean
theorem global_pair_duality_int (n : Nat) (u v : Nat → Nat) (cu cv : Nat → Int)
    (h_bin : ∀ e, u e + v e ≤ 1) :
    sumRangeI n (fun e => cu e * (u e : Int) + cv e * (v e : Int)) ≤
    sumRangeI n (fun e => pairCapZ (cu e) (cv e))
```

This immediately yields the universal integer Farkas conflict theorem:
```lean
theorem global_farkas_integer_conflict
    (cu cv : Nat → Int) (TotalDemand : Int)
    (h_deficit : sumRangeI 420 (fun e => pairCapZ (cu e) (cv e)) < TotalDemand) :
    ¬ ∃ (u v : Nat → Nat),
        (∀ e, u e + v e ≤ 1) ∧
        sumRangeI 420 (fun e => cu e * (u e : Int) + cv e * (v e : Int)) = TotalDemand
```

### 5.2 Local System and Alive Masks

The local single-orbit $K_5$ system is formalized as:
```lean
structure LocalK5Assignment where
  u : Nat → Nat
  v : Nat → Nat

structure LocalK5System where
  Au : Nat → Nat → Nat
  Av : Nat → Nat → Nat
  b  : Nat → Nat
  aliveU : Nat → Bool
  aliveV : Nat → Bool

def SatisfiesLocalK5 (sys : LocalK5System) (x : LocalK5Assignment) : Prop :=
  (∀ p, p < 20 → x.u p + x.v p ≤ 1) ∧
  (∀ p, p < 20 → sys.aliveU p = false → x.u p = 0) ∧
  (∀ p, p < 20 → sys.aliveV p = false → x.v p = 0) ∧
  (∀ i, i < 10 → sumRange 20 (fun p => sys.Au i p * x.u p + sys.Av i p * x.v p) = sys.b i)
```

### 5.3 Sparse Integer Dual Embedding

The mapping from a 10-entry local dual vector to $\mathbb{Z}^{420}$ is defined as:
```lean
def embedDual (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat) : Int :=
  if i ≥ 420 then 0
  else if i ≥ 10 * oStar ∧ i < 10 * oStar + 10 then
    if bGlobal i = 0 then -2
    else yLocal (i - 10 * oStar)
  else
    if bGlobal i = 0 then -2
    else 0
```

The module proves four structural theorems establishing the algebraic partition of `embedDual`:
1. `embedDual_out_of_bounds`: out-of-bounds indices have weight 0 (axiom-free `[]`).
2. `embedDual_zero_funnel`: zero-funnel equations ($b=0$) receive weight $-2$ (`[propext, Quot.sound]`).
3. `embedDual_local_active`: active equations in orbit $o^*$ receive $y_{\text{local}}$ (`[propext, Quot.sound]`).
4. `embedDual_external_active`: active external equations receive weight 0 (`[propext, Quot.sound]`).

### 5.4 Master Refutation Bridges

The connection to `QuotientSystem Q S` and hypothesis $hZ_2$ is established in Section 4 of `Conway/Z2K5Propagator.lean`:
```lean
theorem no_quotient_system_of_integer_bucket_farkas
    (extract_sys : ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Int),
          sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) = totalDualDemandZ sys y ∧
          sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) < totalDualDemandZ sys y) :
    ¬ ∃ Q S, QuotientSystem Q S

theorem no_involution_of_integer_bucket_farkas
    (extract_sys : ...) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

Both theorems are certified with `#print axioms` showing strictly standard foundations `[propext, Quot.sound]` with zero `sorryAx` and zero `Classical.choice`. Both are implications: their hypothesis `extract_sys` is equivalent to ¬∃ QuotientSystem, so they reduce nothing (F3).

---

## 6. Verification and Independent Reproduction Commands

To independently verify and audit all claims in this note, execute the following commands in the repository root:

### 6.1 Lean 4 Kernel Compilation and Axiom Verification
```bash
# 1. Clean build of the propagator module and bridge
lake build Conway.Z2K5Propagator Conway.Z2QuotientBridge

# 2. Kernel axiom check (verify 0 sorry, 0 Classical.choice)
lake env lean Conway/Z2K5Propagator.lean
```
*Expected Output*: Exit code 0, 0 errors, 0 warnings. All `#print axioms` output displays a subset of `[propext, Quot.sound]`.

### 6.2 Deterministic Unit Test Suite
```bash
# Run the complete test suite covering column sums, integer certificates, and 6 survivors
python3 -m pytest tests/test_k5_bound_propagator.py -v
```
*Expected Output*: 4 passed tests covering:
- `test_k5_column_sum_property` (PASSED)
- `test_exact_integer_dual_certificate_r00_81` (PASSED: LHS=4, RHS=2, GAP=+2)
- `test_round1_kills_three_survivors` (PASSED: r00_81, r07_126, r07_214 killed)
- `test_round2_kills_r07_108_and_r04_145` (PASSED: virtual zeros eliminate remaining survivors)

### 6.3 Full 1,741 SYSA Corpus Sweep Reproduction
```bash
# Execute the corpus audit with 8 multiprocessing workers
python3 scripts/audit_k5_corpus.py --workers 8 --output scratch/sysa_k5_corpus_results.json
```
*Expected Output*:
- Total witnesses audited: 1,741 / 1,741
- Overall Kill Rate: 100.00%
- Survivors: 0
- JSON summary written to `scratch/sysa_k5_corpus_results.json`

---

## 7. Forensic Caveats and Epistemological Scope

1. **Step 1 Unconditional Status (`PENDING`)**:  
   While 2-round $K_5$ bound propagation refutes 100% of the 1,741 SYSA witness corpus and 100% of the fifty-pass survivors, this empirical elimination operates on candidate skeletons generated by PRNG searches. Proving that **every** sound skeleton admits an integer Farkas conflict in the Lean 4 kernel without hypotheses remains **`PENDING`**. A decision tree over demand vectors alone cannot close this step: the demand $b = 0$ is satisfied by $u = v = 0$, so no Farkas leaf refutes that branch (F5), and a coverage argument must restrict $b$ to vectors realizable by a `QuotientSystem`.
2. **Horn Clause Elimination vs Monolithic Dual**:  
   In Round 1, the $-2$ weight on raw zero-funnels embeds directly into a single global vector $Y \in \mathbb{Z}^{420}$. In Round 2, virtual zero-funnels represent 2-round bound propagation (equivalent to unit propagation on Horn clauses). No Lean formalization of Round 2 sequential elimination or of positive combinations of neighbor dual vectors exists; both are **`PENDING`**.
3. **Floating-Point Scope (F8)**:  
   The round-1 certificate $LHS = 4, RHS = 2, GAP = +2$ for `r00 att 81` is an exact algebraic integer identity and does not depend on LP tolerance $\epsilon$. This holds only for the 1,520 round-1 records. Rounds 2-6 gaps are local and depend on float-LP virtual-zero deductions; round-99 gaps are rounded float LP deficits; the 3 gap-0 records are refuted only by float LP (F8).
4. **Boundaries of Local $K_5$ Bound Propagation**:  
   While Two-Round $K_5$ bound propagation refutes 100% (6 / 6) of fifty-pass survivors and 98.97% (1,723 / 1,741) of the full SYSA corpus in $\le 2$ rounds, single-orbit local propagation is not universally exhaustive in 2 rounds:
   - 10 witnesses (0.57%) require between 3 and 6 rounds of virtual zero propagation before an isolated orbit becomes infeasible.
   - 8 witnesses (0.46%) reach a local propagation fixpoint where all 42 single-orbit subsystems remain locally feasible, and refutation is achieved only via the coupled global 420-equation LP.
   - 21 witnesses yield dual gaps $< 2.0$ (18 with $GAP = 1.0$, and 3 with $GAP = 0.0$ on naive local integer rounding).  
   Thus, local $K_5$ bound propagation serves as a highly efficient local sieve (eliminating nearly 99% of skeletons in $\le 2$ rounds), but a complete refutation requires accounting for higher-round cascades and global coupling.
