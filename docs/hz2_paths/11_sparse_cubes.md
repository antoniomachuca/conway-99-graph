# Path 11. The sparse kind-2 cubes

Date: 2026-10-22. Status of hZ2: **PENDING**.

Update 2026-10-23: Theorem P is PROVED (choice-free) in Lean. `Matrix99.Z2NoTwinEdge.noTwinEdge` (Conway/Z2NoTwinEdge.lean, axioms [propext, Quot.sound]) excludes a twin matching edge for every edge, and `noInvolution_iff_q0` reduces hZ2 to case q0. See 12_theoremP_lean.md. Where this note calls Theorem P hand-derived, it predates the formalization.

Scope: the 21 open cubes of 10_twin_count.md ("Status of the 34 hard cubes", 15:45 CEST). Hand derivation came first. The computations are small pysat and HiGHS (SciPy `milp`) checks on the Mac and screens on the 363 control involutions. I did not log in to omarchy, did not start or stop any CaDiCaL or Kissat process, and did not commit. One early pysat probe ran about 8 minutes, over the 5-minute rule, because pysat's CaDiCaL 1.5.3 ignored the interrupt. I stopped it and it gave no result. Every later solver call ran in a child process with a hard kill at 280 s or less.

## Short answer

1. One new statement removes cube 854. Theorem P (section 1) says that at k = 14 no matching edge is twin. Status: hand-derived, not formalized, so not PROVED in the sense of AGENTS.md. Its only k = 14 input is `Z2TwoTwin.sB_oneG`, which is PROVED (choice-free). The other inputs are k-general facts at the vertex level. Each of them holds on all 2,832 (involution, twin edge) pairs of the controls. The proof is a parity count over a triangle of matching edges.
2. Theorem P covers all 122 cubes of case q1 (one vertex of K-degree 6), not only 854. Sweep 1 closed the other 121 within pysat budgets without DRAT (EXPLORED). It also re-proves case q2 independently of `noTwoTwin`.
3. After Theorem P the open list is the 20 cubes of case q0: 0, 278, 897, 899, 901, 951, 958, 985, 989, 993, 994, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009. For 958, the Mac CaDiCaL run reported `s UNSATISFIABLE` at 18:10 (24,411,733 conflicts). drat-trim on its 3.8 GB proof was still running at 18:22, so 958 is not certified (section 5). For these 20 cubes I found no excluding argument. The mechanism of Theorem P needs the saturation step `sB_oneG` at a twin edge, and no edge of a q0 cube is twin.
4. Question 3. The full quotient (Q, S) and the flip-invariant residual are the same constraint set (section 4.1, hand-derived converse of `quotient_forward`). Theorem P uses which of the two vertices of an orbit is adjacent, so it lives in (S) and (So), not in the even quotient. Whether the even quotient of cube 0 or of cube 854 is satisfiable is still open. No symmetric even-quotient solution exists for the groups I tried (sections 2.3 and 3.1).
5. Forensic note on cube 957. 10_twin_count.md lists 957 as certified on the Mac with the portable-disk tools. `/Volumes/Untitled/conway_tools/work/` holds a log and a drat-trim check file for each of the other 12 certified cubes but nothing for 957, `status_mac.log` has no 0957 line, and the worktree has no `kc_0957` file. The claim is false according to the current state of the repository. A certificate may exist on omarchy, which I did not inspect.

## Notation

As in 09_twin_edges.md and 10_twin_count.md. N(a) has edges 0..6. Edge v has the points 2v (even end) and 2v + 1 (odd end), and x' = x XOR 1 is the twin of x. The involution is t, which acts on far vertices as flip84. A far vertex is a pair of points in different edges.

For Theorem P, edge 0 is the twin edge. Its points are p = 0 and p' = 1, and Y = {1, ..., 6}. W is the set of the 60 far vertices that do not meet edge 0. These are exactly the non-twin pairs of points of Y, and NT denotes that set of 60 pairs. The base of a pair is its set of two edges. For v ∈ W:

- Φ(v) = {z : {p, z} ~ v};
- Ψ(v) = {z : {p', z} ~ v}.

Vertex-level facts used:

- incidence (fact 3.2, `Z2Quotient.incidence`): for a point b and a far vertex y, #{far z ∋ b : z ~ y} + [b ∈ y] + [b' ∈ y] = 2;
- λ = 1 and μ = 2;
- twin edge 0 means μ_p = ν̃_p = t at both points of edge 0 (09_twin_edges.md, Step 1). In graph terms, {p, u} ~ {p, u'} and {p, u} ~ {p', u} for every point u of Y.

## 1. Theorem P: no twin edge at k = 14

**Theorem P** (hand-derived; k = 14). No flip84-invariant Conway residual has a twin matching edge. Equivalently, in the quotient of such a residual no edge has all six bases through it of kind 2.

By the 2^7 ⋊ S7 relabelling it is enough to treat edge 0. The cube generator `kcubes.py` puts the vertex of largest K-degree at edge 0, so the edge-0 statement covers every q1 cube as written.

### Proof

**Step 1** (k-general; incidence, flip invariance). For v ∈ W, |Φ(v)| = |Ψ(v)| = 2 and Ψ(v) = tΦ(tv).

- Incidence with b = p and y = v gives exactly 2 far neighbours of v that contain p. They are the vertices {p, z} with z ∈ Φ(v). The same holds for p'.
- {p', z} ~ v holds iff t{p', z} = {p, z'} ~ tv, that is iff z' ∈ Φ(tv).

**Step 2** (k-general; μ_p = t, λ = 1, μ = 2). Φ is a bijection from W onto NT.

- Φ(v) is never a twin pair. If Φ(v) = {x, x'}, then v is a common neighbour of {p, x} and {p, x'}. These two are adjacent (μ_p = t) and already have the common neighbour p, which contradicts λ = 1.
- Let x, w be points in different edges of Y. Then {p, x} and {p, w} are not adjacent. Their common neighbours are p and exactly one far vertex. That vertex is not {p, x'}, since {p, x'} ~ {p, w} only for w = x. It is not {p', x} either, since {p', x} ~ {p, w} only for w = x (ν̃_p = t). So it lies in W, and it is the unique v with Φ(v) = {x, w}.
- |W| = |NT| = 60.

**Step 3** (k-general; μ_p = ν̃_p = t, incidence). For points z ∈ E_b and x ∈ E_s, with b ≠ s in Y:

 #{v ∈ W : z ∈ v, x ∈ Φ(v)} = 2.

These v are the far neighbours of {p, x} that contain z. Incidence with b = z and y = {p, x} gives exactly 2 of them. Neither one is {p, z}, which is adjacent to {p, x} only if z = x'. Neither is {p', z}, which is adjacent to {p, x} only if z = x. So both lie in W.

**Step 4** (k = 14; `sB_oneG`, `sB_zero_K2`, Step 1). For every v ∈ W, the bases of v, Φ(v) and Ψ(v) are pairwise disjoint and partition Y, that is, they form a 1-factor of K6 on Y.

- Let s ∈ Y not be in the base of v. Then the base {0, s} is disjoint from the base of v. Every base through edge 0 is kind 2, and e1 {0, s} = 0 in the table `e1t`, so `sB_oneG` gives mass exactly 1 on {0, s}. At the vertex level, v has exactly one neighbour among {p, z}, {p, z'}, {p', z}, {p', z'} with z ∈ E_s. So exactly one point of E_s lies in Φ(v) ∪ Ψ(v).
- For s in the base of v, `sB_zero_K2` gives mass 0 on {0, s}, so no point of E_s lies in Φ(v) ∪ Ψ(v).
- Since |Φ(v)| = |Ψ(v)| = 2, the four points of Φ(v) ∪ Ψ(v) lie one in each of the four edges of Y outside the base of v.

The number of bases {0, s} disjoint from the base of v is m − 3 = 4. That equals the (Ue) total 4. This is the only place where k = 14 enters. At k = 22 there are eight such bases for the same total (09_twin_edges.md, T4), and Step 4 fails (screen TP3 below).

**Step 5** (definitions). Fix the triangle T = {1, 2, 3} ⊂ Y. For v ∈ W put

- k(v) = |base Φ(v) ∩ T|;
- m(v) = the number of edges s ∈ T such that v contains the even point 2s;
- e_T(v) = |base(v) ∩ T|.

Over each of the three bases inside T there are two orbits of W. In one of them, each vertex has its two T-points of the same parity: {even, even} together with its t-image {odd, odd}. Call these three orbits E3. For a t-orbit o = {v, tv} of W put

 f(o) = [o ∉ E3] + Σ_{u ∈ o} ([k(u) = 2] + k(u) m(u)),

and let S be the sum of f(o) over the 30 orbits.

**Step 6** (Steps 2 and 3). S = 63.

- Σ_o [o ∉ E3] = 30 − 3 = 27.
- Σ_{v ∈ W} [k(v) = 2] counts the v for which Φ(v) is a pair inside the six points of T. By Step 2 this is the number of such pairs, 3 · 4 = 12.
- If an edge s2 is in the base of v, it is not in the base of Φ(v). So k(v) m(v) = Σ_{s2 ∈ T, 2·s2 ∈ v} Σ_{s ∈ T, s ≠ s2} [s ∈ base Φ(v)]. Summed over v, each of the 6 ordered pairs (s2, s) contributes 2 + 2 = 4, by Step 3 applied to the even point of s2 and to each of the two points of E_s. The total is 24.
- So S = 27 + 12 + 24 = 63, which is odd.

**Step 7** (Steps 1 and 4). Every f(o) is even. So S is even, which contradicts Step 6.

The base of Ψ(v) is the base of Φ(tv) (Step 1), so k(tv) = |base Ψ(v) ∩ T|. By Step 4, e_T(v) + k(v) + k(tv) = 3. Also m(tv) = e_T(v) − m(v), because t swaps the two points of each edge. The cases are:

- e_T = 2 and o ∈ E3. One vertex u of o has m(u) = 2, the other has m = 0, and k(v) + k(tv) = 1. So f(o) = 0 + 2 k(u), which is even.
- e_T = 2 and o ∉ E3. Both vertices have m = 1, so f(o) = 1 + k(v) + k(tv) = 2.
- e_T = 1, with m(v) = 1 and m(tv) = 0 after renaming. Then f(o) = 1 + [k(v) = 2] + k(v) + [k(tv) = 2] with k(v) + k(tv) = 2. This is 4, 2 or 2 for (k(v), k(tv)) = (2, 0), (1, 1), (0, 2).
- e_T = 0. Both vertices have m = 0, and k(v) + k(tv) = 3 with each at most 2. So exactly one of them is 2 and f(o) = 2. ∎

### Screens on the controls

Only Step 4 uses k = 14. The other steps were checked on every control involution with a twin edge. That gives 18 (involution, twin edge) pairs from Paley(9), 2,673 from BvLS, 33 from Γ′, 27 from Γ₃ and 81 from Γ₄. Γ₃ and Γ₄ have exactly one twin edge, which is the situation of cube 854. Status of all screens: EXPLORED.

| check | step | k = 22 (2,814 pairs) | k = 4 |
|---|---|---|---|
| TP1: Φ(v) is non-twin and Φ is a bijection onto NT | 2 | holds in all | vacuous (W is empty) |
| PSI: Ψ(v) = tΦ(tv) | 1 | holds in all | vacuous |
| TP2: the bases of v, Φ(v), Ψ(v) are pairwise disjoint | 4, first half | holds in all | vacuous |
| TP3: they cover all edges other than the twin edge | 4 | fails in all, as a k = 14 step must; each vertex has 4 uncovered edges (720 per configuration) | vacuous |
| TP5 / M1: the count of Step 3 equals 2 | 3 | holds in all | vacuous |
| P1: Σ_v [k(v) = 2] = 12, every triangle T of non-twin edges | 6 | holds, 42,480 (involution, T) cases | n/a (m = 2) |
| P2: Σ_v k(v) m(v) = 24 | 6 | holds, 42,480 cases | n/a |
| P5: f(o) is even on every orbit with e_T + k(v) + k(tv) = 3 | 7 | holds; at k = 22 every odd f(o) sits on an orbit that violates this identity | n/a |

P1, P2 and P5 used the first twin edge of each involution and all 120 triangles of the other edges. At k = 22 the sum S is also odd: it equals 87 + 12 + 24 = 123, which forces some odd f(o). The screen finds all of them on orbits where the identity of Step 4 fails, so the argument stops exactly at Step 4 there.

Step 7 was also checked by enumeration, with code that shares nothing with the solver encodings (`verify_parity.py`). For each of the 30 orbits and each of the 96 choices of (Φ(v), Φ(tv)) allowed by Step 4, f(o) is even: 2,880 cases, no exception.

### How it was found

The vertex-level data at the twin point were encoded as one option per orbit: the ordered pair (Φ(v), Φ(tv)), 96 options per orbit, 2,880 0/1 variables in all. The rows are:

- one option per orbit;
- C1 (Step 2);
- C4: #{v : z ∈ Φ(v), x ∈ Φ(tv)} = 2, which is μ = 2 for {p, z} and {p', x'};
- a balance law BAL (section 2.2), equivalent to Step 3 given C1.

Computational history (all EXPLORED):

- HiGHS reported the integer program infeasible in 50.9 s and 43.1 s (two runs, default order). The LP relaxation is feasible (0.4 s).
- The same rows in two shuffled orders, a formulation with one variable per (point x, pair) ("G_x"), and pysat on three encodings all ran out of time (200 to 280 s each). The solver verdict alone is weak evidence.
- Without Step 3 (rows C1 and C4 and the base conditions only), pysat finds a solution at once. So Step 3 is the ingredient that matters.
- Gaussian elimination modulo 2 found the rows inconsistent (rank 132 at the point of inconsistency). The certificate has 45 rows:
  - 27 orbit rows (all orbits except {2,4}, {2,6}, {4,6}, the E3 orbits for T = {1, 2, 3});
  - the 12 C1 rows of the non-twin pairs among the points 2..7;
  - the 6 BAL rows with letter (own point, even) at s'' and position Φ at s, for the ordered pairs (s, s'') inside {1, 2, 3}.
  Their sum has an even coefficient on each of the 2,880 variables and right-hand side 39, which is odd. I re-checked this by summing the 45 rows directly.
- Theorem P is this certificate written as a count. Mod 2 the BAL rows say the same as Step 3, and C4 is not used.

### What it removes

- Cube 854 (K = K₁,₆), the only open q1 cube, at the level of residuals. It does not refute the Python CNF `kc_0854.cnf`, which encodes the even quotient (section 4.2).
- All 122 q1 cubes, by the same argument.
- Case q2, independently of `noTwoTwin`: two twin edges contain one.
- Runs T1 and twin_e0 of 01_twin.md (exactly edge 0 twin; twin star maps on edge 0). T1 was killed at 4 h without an `s` line, and twin_e0 ended `s UNKNOWN` after 823,901 conflicts. Theorem P excludes both configurations at the residual level. A parity count of this shape tends to need long resolution proofs. That fits the timeouts, but it is a remark about proof shape, not a measurement of the solver.

The CaDiCaL job on `kc_0854` that was running on the Mac at 16:56 works on the even quotient. Theorem P does not apply to that CNF, so the job may never end UNSAT. A SAT answer would not contradict Theorem P; it would show that the even quotient of 854 is satisfiable. I did not stop or change the job.

### What a Lean proof needs

A file in the style of `Conway/Z2TwoTwin.lean` (674 lines), for example `Conway/Z2OneTwin.lean` with a theorem `noOneTwin : ¬ ∃ X, FlipConway X ∧ ∀ c, inB 0 c = true → K2 X c`. Ingredients:

- Φ and Ψ as functions of X: the points z with X v {p, z} = 1 and X v {p', z} = 1.
- Steps 1 to 3 from `Z2Quotient.incidence` and the λ, μ clauses of `ConwayAdj`.
- Step 4 from `sB_oneG` and `sB_zero_K2`, translated from Q to X through Q X o c = X (rep o) (rep c) + X (rep o) (flip84 (rep c)).
- Steps 6 and 7 as finite sums over the 30 orbits, with the per-orbit parity checked by `decide +kernel` over the 96 options of each orbit.

Not attempted here.

## 2. Cube 854 before Theorem P

These results are superseded for 854. They are recorded because they show which part of the argument the even quotient cannot see.

### 2.1 Even quotient: the inside system (hand-derived, k = 14)

Write x_a and x̄_a for the two orbits over {0, a}, a ∈ Y, and "inside orbits" for the 30 orbits over bases inside Y.

1. `sB_oneG` and `sB_zero_K2` at edge 0. Every inside orbit w over e meets exactly one of x_s, x̄_s for s ∈ Y ∖ e (its colour χ_s(w)) and neither for s ∈ e.
2. (U) at (x_a, x_a'), where Mq = 1 and Q = 0. The 12 inside orbits over bases inside Y ∖ {a, a'} take each colour pair (χ_a, χ_a') exactly 3 times.
3. (U) at (x_a, w). If a ∉ e(w), w has inside mass 3 on its own colour class C_a and 2 on the other. If a ∈ e(w), it has mass 3 on each.
4. With f_a = 1 on one colour class, −1 on the other, 0 on the orbits through a: Q_Y f_a = f_a, and f_a ⊥ f_a' by item 2. Here Q_Y is the 30 × 30 inside block. Inside (U) reads Q_Y² + Q_Y = 12 I + 3 J − (3/2) Mq_Y − F/2 with F = Σ_s f_s f_sᵀ. Together with inside (Ue), this forces the spectrum of Q_Y to be 8, 3^9, 1^6, (−1)^5, (−4)^9.
5. (U) at the inside mates w, w̄ gives Σ_{s ∉ e} f_s(w) f_s(w̄) ≤ −2 Q(w, w̄).

I found no contradiction from items 1 to 5. Their k-general parts are F1 to F3 of 10_twin_count.md, already screened in 09_twin_edges.md (T1 to T5). Items 2 to 5 use k = 14 through item 1 and cannot be screened at k = 22.

### 2.2 Vertex level (hand-derived, k = 14)

1. Each v ∈ W has a letter at every s ∈ Y. The letter is (own, Φ or Ψ) together with the sign of the point in E_s. By Step 4 every letter exists. For each s, the six letter classes have 10 vertices each.
2. The graph A_W induced on W is 8-regular. By Step 3 and its analogues for Ψ and for own points, each of the six-class partitions is equitable. Its quotient matrix has 1 within an (own, Φ, Ψ) pair, 1 to the same sign of another position and 2 to the opposite sign, with eigenvalues 8, 1, 1, −1, −1, −2.
3. λ = 1 and μ = 2 on W give A_W² + A_W = 12 I + 2 J − Σ_s R_s R_sᵀ, where R_s is the 60 × 6 indicator matrix of the classes of s.
4. Traces force the spectrum of A_W to be 8, 3^18, 1^12, (−1)^10, (−2)^6, (−4)^13. As a check, tr A_W³ = 120 equals 6 times the 20 lines inside W. At k = 14 each vertex of W lies on exactly one line inside W; at k = 22 it lies on m − 6 = 5 (screen TP6). The odd part has spectrum 3^9, 1^6, (−1)^5, (−2)^6, (−4)^4.
5. Balance law BAL (k-general). For s ≠ s'', each letter class at s'' and each position at s, the signs at s sum to 0. Proof: u = R_s c with c odd under the sign swap is an eigenvector for −2 or 1, and uᵀ(A_W² + A_W)u = 2|u|² together with item 3 forces R_{s''}ᵀ u = 0. BAL held on all 2,832 control pairs, with the uncovered letters skipped at k = 22.

Items 1 to 4 are consistent with each other. The contradiction appeared only after combining Step 2, Step 3 and Step 4 in a parity count.

### 2.3 Symmetric probes of the even quotient of 854 (EXPLORED)

CNF of `qcnf.py` (even), restricted to solutions invariant under a group of matching-preserving point permutations that fix edge 0. One variable per class of orbit pairs. pysat CaDiCaL 1.5.3, hard kill at 120 s.

| group on edges 1..6 | result |
|---|---|
| Z5 = ⟨(1 2 3 4 5)⟩ | UNSAT, 50,777 conflicts |
| Z5 with a flip on edge 1 | UNSAT, 1 conflict |
| Z6 = ⟨(1 2 3 4 5 6)⟩ | UNSAT, 1,001 conflicts |
| Z6 with a flip on edge 1 | UNSAT, 1 conflict |
| ⟨(1 2 3)(4 5 6), (1 4)(2 5)(3 6)⟩ ≅ Z6 | UNSAT, 4,423 conflicts |
| ⟨(1 2 3)⟩, fixing 4, 5, 6 | UNSAT, 27 conflicts |
| ⟨(1 2 3)(4 5 6)⟩ | no verdict at 120 s |

So no even-quotient solution of 854 is invariant under these groups. This says nothing about solutions without symmetry.

## 3. Case q0 (no twin edge): ideas tried

### 3.1 Symmetric probes of K = ∅ (EXPLORED)

Same method as section 2.3, with all 21 mate entries forced below 2. For the trivial group the symmetric encoder has the same variable and clause counts as `qcnf.py` (168,315 and 1,004,199); I compared counts, not clause sets.

| group | pair classes | result |
|---|---|---|
| Z7, edges i → i + 1 | 123 | UNSAT, 822,088 conflicts, 233.6 s |
| F21 = Z7 ⋊ Z3 | 41 | UNSAT, 4,918 conflicts |
| Z7 with a flip on edge 0 | 123 | no verdict at 280 s |
| Z3, edges i → 2i | 287 | no verdict at 280 s |

Even the Z7-symmetric system needs 822,088 conflicts. A short local refutation of K = ∅, like F1 to F6 for two twin edges, is therefore not to be expected from the even quotient.

### 3.2 Vertex-level facts the even quotient does not contain

**(R2)** (hand-derived, k-general; λ = 1, μ = 2). In the block of edge i, meaning the 12 orbits through i, the two orbits over a base {i, j} have at most one common neighbour inside the block.

Proof. The block is P_μ + P_ν̃ with μ = μ_p, ν̃ = ν̃_p. A common block-neighbour of α(u) and α(u') arises from μ(u) = ν̃(u') or from ν̃(u) = μ(u'). Suppose both hold, with x = μ(u) and y = ν̃(u). Then {p, x} is adjacent to {p, u} and to {p', u}, and {p', y'} is adjacent to both as well. So {p, u} and {p', u} have the three common neighbours u, {p, x} and {p', y'}. That contradicts λ = 1 or μ = 2, whichever applies. ∎

The even quotient allows this configuration: (U) at the mate pair asks only for (Q²)(o, mo) = 2 − Q(o, mo).

- Screen: no mate pair in any block of any control has a common block-neighbour at all. That is stronger than (R2). The stronger statement is not derived. The configuration with a single crossing μ(u) = ν̃(u') is consistent with λ and μ on the vertices involved.
- Cut test (EXPLORED): the even CNF of cube 0 plus the 1,890 clauses of (R2) gave no verdict at 280 s.

Two further facts are known and were already tried without effect: the block is a union of two fixed-point-free involutions (bipartite), and the far graph splits into the point lines and 70 orbits of far lines. Theorem P shows where the missing information sits for a twin edge: in Φ, that is, in S and (So).

### 3.3 The alternating space at k = 14

Let alt be the 21-dimensional space of f with f(mate o) = −f(o). It lies in ker Mq. On ker Mq, Q has eigenvalues 3 (multiplicity 20) and −4 (multiplicity 15) (03_star.md).

1. Dimension count (hand-derived): dim(alt ∩ E_3) ≥ 21 + 20 − 35 = 6 and dim(alt ∩ E_−4) ≥ 21 + 15 − 35 = 1. So at k = 14 there is always a nonzero alternating −4-eigenvector of Q. Extended by 0 on a and N(a), it is a −4-eigenvector of the graph of the form y ↦ x_base(y) g_i(y) g_j(y).
2. For general k the bounds are a + m − n/2 and b + m − n/2. At k = 22 they are 11 and 0. Screen: Γ₃, BvLS and Γ′ have dim(alt ∩ E_−5) = 0, so the second bound is attained there and the statement visibly needs k = 14. Γ₄ has 13 and 8.
3. Identity (hand-derived, any k): tr(A_alt²) = (k − 2) n/4 + s − n/2 + R/4, where A_alt is the compression of Q to alt, s = Σ_c Q(lo c, hi c) and R = Σ_{o,w} Q(o, w) Q(mo, mw). It holds on every control.
4. If Q commutes with the mate permutation (R = 588), then A_alt has only the eigenvalues 3 and −4, and s ≡ 0 (mod 7). At k = 14 the all-twin case commutes, by `sB_one`. At k = 22 it does not: BvLS has R = 440 < nk = 2,420.

Obstacle: nothing forces commutation or a value of R for sparse K, and without that the identities are consistent.

### 3.4 Far lines and covered edges (hand-derived, k-general)

A far line has three pairwise point-disjoint vertices (L1). The number c₂(ℓ) of edges of N(a) whose two points ℓ both covers equals the sum of Mq over its three vertex pairs (L3). Summing over all far lines gives Σ_ℓ c₂(ℓ) = m(k − 2) − 2·#arcs, where #arcs = Σ_{i ≠ j} a(i→j) (L2). At k = 14 the sum is 84 − 2·#arcs. L1 to L3 hold on every control (660 far lines each at k = 22).

Obstacle: I found no second way to count Σ c₂, so the identity does not constrain K.

### 3.5 Why Theorem P does not transfer to q0

- Step 2 needs μ_p = t (out-degree 6 at edge 0).
- Step 3 needs μ_p = ν̃_p = t.
- Step 4 needs all six bases through edge 0 of kind 2.

In the 20 open q0 cubes every edge has K-degree at most 4, and in 12 of them at most 2. For an orbit w the (Ue) mass 4 at an edge then falls partly on bases that are not kind 2. These can carry 0, 1 or 2 each, so no 1-factor appears. A parity count of the same kind would need a different source of rigidity.

The method itself may transfer: encode the vertex-level choices at one point as options per orbit and test the linear rows for consistency modulo 2. I have not built such a system for q0.

## 4. Question 3

### 4.1 The full quotient is the residual (hand-derived)

Let (Q, S) satisfy every clause of `QuotientSystem`. Define

- X(rep o, rep w) = (Q(o, w) + S(o, w))/2;
- X(rep o, flip84 (rep w)) = (Q(o, w) − S(o, w))/2;
- extend X by flip invariance.

`Q_one_iff` and the ranges make the entries 0 or 1. The diagonals give X(y, y) = X(y, t y) = 0, and symmetry of Q and S gives symmetry of X.

For far vertices, the equations of A² + A = 12 I + 2J at (rep o, rep w) and at (rep o, flip84 (rep w)) are ((U) + (S))/2 and ((U) − (S))/2. This uses |r_o ∩ r_w| = (Mq + G)/2. For a point and a far vertex, the incidence equations at the two points of an edge are ((Ue) ± (So))/2. The other blocks of `block_A` are fixed and already satisfy the equations.

So every quotient system comes from a flip-invariant Conway residual, and the residual CNF and the full quotient CNF are two encodings of one set. This fits the note in 10_twin_count.md that the residual CNF did not help. Lean has only `quotient_forward`; this converse is not formalized.

### 4.2 Answer

- For cube 854 the needed extra constraint is S, through (S) and (So). Theorem P uses only consequences of (S), (So), (U) and (Ue). They are sound by `quotient_S`, `quotient_So`, `quotient_U` and `quotient_Ue`, all PROVED.
- Whether the even quotient alone already excludes 854 is open. If it does not, `kc_0854` is satisfiable and its run cannot end UNSAT.
- For cube 0 I cannot say which constraint is needed. Possible answers: the even quotient already suffices, S suffices, or no Conway residual exists for any reason. Neither a model nor a refutation was found.
- No even-quotient solution of any K is known at k = 14. Every decided cube was UNSAT: 976 in sweep 1 without DRAT, and the 13 listed as certified in 10_twin_count.md (for 957 see the forensic note).

## 5. Open cubes after this note

From 10_open_cubes.txt and `status_mac.log`, re-read at 18:22. The log's only new line after 15:20 is the 958 verdict at 18:10. The 854 and 951 jobs were still running, and drat-trim was running on 958.

| cube | \|K\| | max degree | K edges | status |
|---|---|---|---|---|
| 854 | 6 | 6 | 01 02 03 04 05 06 | excluded for residuals by Theorem P (hand-derived); `kc_0854.cnf` (even quotient) not refuted |
| 0 | 0 | 0 | none | open |
| 278 | 4 | 2 | 05 06 12 34 | open |
| 897 | 3 | 1 | 01 23 45 | open |
| 899 | 4 | 2 | 01 04 15 23 | open |
| 901 | 4 | 3 | 03 04 05 12 | open |
| 951 | 4 | 2 | 02 03 14 15 | open |
| 958 | 5 | 4 | 01 03 04 05 12 | CaDiCaL `s UNSATISFIABLE` at 18:10, 24,411,733 conflicts; drat-trim running at 18:22; not certified |
| 985 | 3 | 2 | 03 04 12 | open |
| 989 | 4 | 2 | 02 03 12 14 | PROVED at CNF scope (update 2026-10-26): `kc_0989_redo.cnf`, CaDiCaL 2.1.3 `s UNSATISFIABLE`, drat-trim `s VERIFIED` on omarchy, 2026-10-25; AGENTS.md §7 |
| 993 | 5 | 3 | 01 02 03 12 14 | open |
| 994 | 4 | 3 | 01 03 04 12 | open |
| 998 | 5 | 4 | 01 02 03 04 12 | open |
| 999 | 4 | 4 | 01 02 03 04 | open |
| 1002 | 2 | 1 | 01 23 | open |
| 1004 | 3 | 2 | 01 02 13 | open |
| 1005 | 4 | 3 | 01 02 03 12 | open |
| 1006 | 3 | 3 | 01 02 03 | open |
| 1007 | 3 | 2 | 01 02 12 | open |
| 1008 | 2 | 2 | 01 02 | open |
| 1009 | 1 | 1 | 01 | open |

What each idea removes:

| idea | removes |
|---|---|
| Theorem P | cube 854, and all of q1 and q2, at the residual level |
| (R2) and the other cuts of 3.2 | nothing (cube 0 undecided at 280 s with R2) |
| symmetric probes (2.3, 3.1) | only symmetric solutions of 854 and of K = ∅ in the even quotient |
| alternating space (3.3), far lines (3.4) | nothing |
| inside system and W-graph spectra (2.1, 2.2) | nothing on their own |

With Theorem P and `noTwin`, hZ2 reduces, by hand, to the statement that no flip-invariant Conway residual has K without a vertex of degree 6 (case q0). In the cube split that is the 20 open cubes above, plus the 855 q0 cubes closed in sweep 1 without DRAT, plus the 13 q0 cubes listed as refuted with DRAT on the Python CNF. Twelve of those 13 have log and drat-trim files on the portable disk; 957 has none. All of these are EXPLORED.

## 6. Scripts

All scripts are in the scratchpad and are temporary:
`/private/tmp/claude-501/-Users-antoniomachuca-Documents-Conway-s-99-Graph-Problem/c2218755-888f-4754-a168-3ef55e0c6a5d/scratchpad/`.
They should be copied into `scripts/` before anything else cites them. Run them with `python3 -I`. The control loader is `scripts/z2_nontwin_controls.py` with `data/controls/`. Status of all outputs: EXPLORED.

| script | purpose |
|---|---|
| `ctl.py REPO build` | cache of the 363 control quotients, X, star maps (about 2 min) |
| `screen_twinpoint.py` | TP1 to TP6 |
| `screen_bal.py` | C1, PSI, C4, BAL, the equitable partitions, the agreement bound |
| `screen_parity.py` | P1, P2, P5 and the parity of S at k = 22 |
| `verify_parity.py` | enumeration of Step 7 (2,880 cases) |
| `codes854_milp.py`, `core854.py SPEC` | option-per-orbit integer program for HiGHS, with row families |
| `gf2_854.py C1,C4,BAL 2 show` | consistency modulo 2, the 45-row certificate and its re-check |
| `couples.py` | the system without Step 3 (satisfiable) |
| `gx854.py`, `gx854_milp.py`, `card854.py` | other encodings of the twin-point system (no verdict within the caps) |
| `qsym2.py GROUP KSPEC TIMEOUT` | symmetric even-quotient probes (sections 2.3, 3.1) |
| `cuts.py SCRIPTS empty R2 280` | cube 0 with the (R2) cut |
| `screen_alt.py`, `screen_lines.py` | sections 3.3 and 3.4 |

hZ2 stays **PENDING**. Theorem P is hand-derived and not formalized, and case q0 (20 open cubes) is not excluded.

## Review (2026-10-22, 18:45; second agent)

- **Theorem P.** Steps 1–7 were checked by hand, and no gap was found. One citation slip: Step 6 also uses that base(v) and base Φ(v) are disjoint. That is the first half of Step 4, which follows from `sB_zero_K2` and (Ue) and holds for every k (screen TP2). The argument is unchanged.
- **Independent computations (EXPLORED):**
  - `scripts/z2_sparse_verify_parity.py` reproduces the result: 2,880 cases, no odd f(o).
  - A separate re-implementation of Step 7 gives the same result. Step 6 gives 27 + 12 + 24 = 63.
  - A separate control screen on Γ₃ and Γ₄ (108 involutions, one twin edge each) covers |Φ| = |Ψ| = 2, Φ a bijection onto NT, Ψ = tΦ(t·), the Step 3 count 2, and pairwise disjoint bases. All hold in 108/108. The covering half of Step 4 fails in 108/108, as it must at k = 22.
  - `scripts/z2_sparse_gf2_854.py C1,C4,BAL 2 show` re-checks the 45-row certificate (27 orbit, 12 C1, 6 BAL rows; nonzero coefficients mod 2: 0; rhs mod 2: 1).
- **Status.** Update 21:50: Theorem P is PROVED (choice-free) in Lean as `Matrix99.Z2NoTwinEdge.noTwinEdge`, axioms [propext, Quot.sound] (12_theoremP_lean.md; re-checked with `lake build`). With `noInvolution_iff_q0`, hZ2 is exactly case q0.
- **957.** Cube 957 has `s UNSATISFIABLE` and drat-trim `s VERIFIED` on omarchy (`status_cubes.log`, 2026-10-22 14:45 and 14:55). That is one certificate, on the machine with the RAM fault; there has been no Mac rerun. The statement "957 has none" holds for the Mac only. 10_twin_count.md has been corrected.
- **Scripts.** The scripts cited above were copied to `scripts/z2_sparse_*.py`, with their imports renamed. The control cache `ctl_cache.pkl` is rebuilt next to the script.
- **Runs.** The 854 runs (Mac lane, omarchy long run) were stopped at 18:30. Their slots went to 899, 901 and 1005 (omarchy, 24 h, no DRAT) and to cube 0 (Mac, no cap, no DRAT).
