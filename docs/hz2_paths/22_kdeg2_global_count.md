# Path 22. K-degree 2: letter classes, global count, two ends of one pair

Date: 2026-10-28. Status of hZ2: **PENDING**. Status of "K has no vertex of degree 2": **PENDING**. Status of case q0: **PENDING**.

Scope: tasks 1 to 4 of the phase-2 prompt (route (c)1 and (d) of 21_phase2_routes.md). Method: parity and double counting with k = 14 used visibly. Nothing in this note uses the odd eigenlattice, discriminant groups, 7-adic or tight-frame arguments, or lattice embeddings.

Rules followed: no SAT solver and no drat-trim on this Mac, no file importing pysat, no ssh. Every Python run went through `scripts/z2_q0_parity/run_child.py` (`nice 19`, process-group kill at 280 s), the later ones under `caffeinate -i`. No Lean file was written or built: no certificate was found, so there was nothing to formalize. Nothing was committed.

Run caveat: three runs on 2026-10-28 reported wall times of 377 s, 631 s and 970 s against the 280 s budget. `pmset -g log` shows that the Mac entered Maintenance Sleep on battery during those runs. The child was killed when the clock was next read. No process survived (`pgrep -fl global_anchor`: none). Those three runs produced no verdicts that this note uses, apart from the MILP time limits listed in §6.3.

## Short answer

1. **No certificate.** No system built here refutes an edge of K-degree 2 (K = {01, 02}, i.e. edge 0 lies in exactly two kind-2 pairs {0,1} and {0,2}). The same holds for the K-degree-1 case K = {01} with anchors at both ends of the pair. Modulo 2, every drawn star is consistent:
   - one anchor, rank 210;
   - two anchors 0 and 1 at the ends of {0,1}, rank 495 to 496;
   - all seven anchors with all pairwise cross links, rank 2,814 to 2,864.

   The same code finds the known 51-row certificate of Theorem P′ on the positive control K = {01, 02, 03}, so the encoding is not broken.
2. **Letter classes add no linear information.** The letter-class rows (the equitable partition of A_W by the six letter classes at a kind-2 pair, task 1) are a linear consequence of the one-point rows, proved by hand in §3. Numerically, 432 such rows add rank 0 over Q and over GF(2). Any A_W information must enter through integrality, not through linear or parity combinations.
3. **Global count, task 2.** Within one anchor, any count of the form "sum over T of f_T" is already a row combination of the one-point system, so the one-point GF(2) test covers it (§4). A count over all 14 anchors is therefore the 7-anchor system with cross links (the odd anchors are read by flip, §2.2). That system is consistent mod 2 at K = {01, 02} and at K = {01}.
4. **LP and MILP: no verdict about degree 2.** LP infeasibility occurs at K = ∅, {01} and {01,02}. The Farkas certificates are specific to the drawn star. At K = ∅ and K = {01} they are one or two rows that the drawn star itself violates (a C4 row with right-hand side −1). So the random star model is weaker than a real residual, and an LP verdict on a random star says nothing about K-degree 2. Integer feasibility was not decided on any LP-feasible draw (HiGHS time limit, 40 s and 120 s).
5. **New hand-derived facts** (§1, §2):
   - The 3×3 grid lemma. A kind-2 pair is an induced K3□K3 through a. Every vertex outside an induced K3□K3 of an srg(v,k,1,2) has at most one neighbour in it (k-general). Exactly (k−4)(k−14)/2 outside vertices have none. At k = 14 this is S1, with the k-dependence in one factor.
   - Three deficit identities, written with the k = 14 constants and not screened separately.
   - The pins.

   The grid lemma and the pins were screened on the controls with 0 failures, except the k = 14 step of the grid lemma, which fails on every m = 11 grid as it must.
6. **Why this direction stalls** (§7). Every row family used here is a *linear* consequence of λ = 1, μ = 2 identities read at one or several anchors, plus the k = 14 saturation of S1. On the drawn stars the k = 14 input fixes the letters on T but leaves a consistent GF(2) system. The obstruction at degree 3 needed three saturated edges at one anchor; degree 2 gives two, and the third edge r of T is unconstrained. Closing this needs a nonlinear or integral input: the A_W exact-cover structure (§3.4), or star constraints that random draws ignore.

## 1. The 3×3 grid lemma

### 1.1 Statement and proof (k-general part)

Let G be srg(v, k, 1, 2), so v = 1 + k + k(k−2)/2. Let H ⊂ G be an induced K3□K3 (rows and columns are triangles; two cells are adjacent iff they share a row or a column). For x ∉ H put h(x) = |N(x) ∩ H|.

- Σ_{x∉H} h(x) = Σ_{y∈H} (k − 4) = 9(k − 4), because every cell has exactly 4 neighbours inside H.
- Σ_{x∉H} C(h(x), 2) = Σ_{y≠z ∈ H} #(common neighbours of y, z outside H).
  - For y ~ z (18 pairs), λ = 1 and the common neighbour is the third cell of their line, inside H.
  - For y ≁ z (18 pairs), μ = 2 and the two common neighbours are the other two corners of their 2×2 rectangle, inside H.

  Hence the sum is 0.

So h(x) ≤ 1 for every x ∉ H (**G1**, k-general) and Σ h = 9(k−4) (**G2**, k-general). The number of outside vertices with h = 0 is

  (v − 9) − 9(k − 4) = (k² − 18k + 56)/2 = (k − 4)(k − 14)/2.

**G3 (k = 14).** Every vertex outside H has exactly one neighbour in H if and only if k ∈ {4, 14}. At k = 22 (the m = 11 controls) exactly 72 outside vertices have no neighbour in H.

### 1.2 Kind 2 is a grid through a

Fix the involution t with one fixed vertex a and the labels of the earlier notes: N(a) = {0..13}, edge i = {2i, 2i+1}, x' = x ^ 1, and the far vertex {x, y} is the far vertex with N({x,y}) ∩ N(a) = {x, y}. For edges i ≠ j put L_i = {a, 2i, 2i+1}, and for x ∈ edge i, y ∈ edge j let g(x, y) = {x, y}. The nine vertices L_i ∪ L_j ∪ {g(x,y)} form an induced K3□K3 with rows indexed by L_i and columns by L_j if and only if

- {x, y} ~ {x, y'} for all four (x, y): the star μ_x is the twin map on edge j, i.e. a(i, j) = 1 in the skeleton of §2.2, and
- {x, y} ~ {x', y} for all four (x, y): a(j, i) = 1.

The diagonal pairs {x,y}, {x',y'} are then non-adjacent. If they were adjacent, the edge {x,y}–{x',y'} would lie in the two triangles through {x,y'} and through {x',y}, which contradicts λ = 1. Section 2.2 shows that a(i,j) = a(j,i) = 1 is kind 2 of {i, j}. So the kind-2 pairs are exactly the grids through a, and K is the set of grids through a.

t acts on such a grid as (r, c) ↦ (−r, −c) on Z3², fixing only a. A t-invariant grid not through a would carry a fixed-point-free involution on 9 points, which is impossible. Hence the t-invariant grids are exactly the |K| grids through a, the other grids pair up, and

  #grids(G) ≡ |K| (mod 2).

### 1.3 Relation to S1

Take H the grid of a kind-2 pair {0, s}. The outside vertices are:

- the 10 points of N(a) off edges 0 and s, each adjacent to a;
- the far vertices meeting edge 0 or s in one point, each adjacent to that point;
- the far vertices avoiding edges 0 and s.

G3 says that each of the last kind has exactly one of the four cells g(x,y) as a neighbour. That is S1 (`Z2Q0Deg3.sB_oneK`, PROVED (choice-free), [propext, Quot.sound]) at the vertex level. The proof above is the same double count as the Lean proof (2·(12−2) = 20 = 2·C(5,2) there, 9(k−4) = v − 9 here). Its gain is presentation: the k = 14 input is the factor (k−14). It also applies to grids not through a, which S1 does not mention. Those grids are not used below.

### 1.4 Screen

`scripts/z2_q0_global/screen_grid.py` enumerates all induced K3□K3 in the five control graphs and checks G1, G2, G3 on every grid.

| graph | v | k | grids | G1 fails | G2 fails | G3 fails | h-histogram per grid |
|---|---|---|---|---|---|---|---|
| Paley(9) | 9 | 4 | 1 | 0 | 0 | 0 (vacuous) | none outside |
| Γ₃ | 243 | 22 | 621 | 0 | 0 | 621 | h=0: 72, h=1: 162 |
| Γ₄ | 243 | 22 | 837 | 0 | 0 | 837 | h=0: 72, h=1: 162 |
| Γ′ | 243 | 22 | 405 | 0 | 0 | 405 | h=0: 72, h=1: 162 |
| BvLS | 243 | 22 | 1485 | 0 | 0 | 1485 | h=0: 72, h=1: 162 |

The 72 matches (22−4)(22−14)/2. G3 fails on every k = 22 grid, as a step using k = 14 must. Status: EXPLORED (screen); the lemma itself is a hand proof, not formalized.

## 2. Star skeleton, pins, deficit identities

The pins and the skeleton (§2.1, §2.2) are k-general: each reads one adjacency bit from two places. The deficit identities (§2.3) are written with the k = 14 constants.

### 2.1 Pins

For an anchor point u and a far vertex v = {x, y} avoiding the edge of u, Φ_u(v) = {z : {u, z} ~ v} (notes 16, 19). Two pins fix Φ_u(v) on the points of v's own edges:

- **PIN1.** x ∈ Φ_u({x,y}) iff μ_x(u) = y. Both sides are the bit {u,x} ~ {x,y}.
- **PIN2.** x' ∈ Φ_u({x,y}) iff ν̃_x(y) = u'. Both sides are the bit {u,x'} ~ {x,y}, using {p,w} ~ {p',β_p(w)} with ν̃_p = β_p(·)'.

Notes 16 and 19 left these bits free in the option lists. Here they filter the options (`build_options(..., use_pins=True)`).

### 2.2 Skeleton

Put a(i, j) = [μ_{2i} is the twin map on edge j]. Then:

- **ODD.** μ_{p'}(x) = μ_p(x')' and ν̃_{p'}(x) = ν̃_p(x')' (flip). So a(i,j) is also [μ_{2i+1} twin on edge j].
- **CROSS.** ν̃_p(u) = u' iff μ_u(p) = p'. Both sides are the bit {p,u} ~ {p',u}. So ν̃_{2i} is twin on edge j iff a(j, i) = 1.
- Q(o, mate o) = a(i, j) + a(j, i) for an orbit o over {i, j}. This identity is checked by `z2_nontwin_controls.py validate` ("Q(o,mate) = a(i->j) + a(j->i)"). Hence kind 2 of {i, j} iff a(i,j) = a(j,i) = 1, i.e. iff μ_{2i} and ν̃_{2i} are both twin on edge j. This is how §1.2 reads kind 2 as a grid.

Stars at different points interact only through CROSS. Every other link between anchors goes through the far-vertex option variables (the cross links of §4).

### 2.3 Deficit identities

For a far orbit o and an edge-pair c (sB, Q and mate as in notes 11 and 14):

- (D1) Σ_{c disjoint from base(o)} (1 − sB(o, c)) = 2 − Q(o, mate o).
- (D2) Σ_{o disjoint from c} (1 − sB(o, c)) = 4 − 2Q_c.
- (D3) Σ_{o ∈ W, o meets c = {0,s} at s} sB(o, c) = 4 − 2Q_c.

(D1) is the row sum of o: 2(k−4) = 20 at k = 14, split between the orbits disjoint from base(o), the orbits meeting it, and the mate. (D2) and (D3) are the row sums of the two orbits over c, split the same way. At k = 14 the disjoint count is 2·C(5,2) = 20. (D2) at Q_c = 2 is S1. The constants 2 and 4 use k = 14 through the orbit counts (20 disjoint orbits). At k = 22 the disjoint side has 72 orbits and S1 fails (§6.4), so (D2) and (D3) are not k-general as written. These are recombinations of the rows `Q_row`/`sum42` of note 14. They were used here as consistency checks of the encoder, not as new constraints. They were not screened separately; the S1 screens of §6.4 cover the underlying row identities.

### 2.4 Screen

`scripts/z2_q0_global/screen_pins.py` on the 363 control involutions of the q0 cache (354 with m = 11, 9 with m = 2):

| identity | checks | failures |
|---|---|---|
| NUDEF (definition of ν̃) | 155,832 | 0 |
| ODD (μ and ν̃ flip) | 155,832 | 0 |
| CROSS | 155,832 | 0 |
| MUFPF (μ_p, ν̃_p fixed-point-free involutions) | 155,832 | 0 |
| PIN1 + PIN2 | 2,803,680 | 0 |

All are k-general, as expected. None uses k = 14, so none must fail on m = 11.

## 3. Task 1: letter classes and A_W

### 3.1 The equitable partition

Anchor point 0, kind-2 pair {0, s}, grid H_s. On W (the 60 far vertices avoiding edge 0), let π_s(v) be the unique cell of H_s adjacent to v (G3). Its image lies in the prism P_s = H_s ∖ L_0 (six cells, K3□K2). The six fibres of π_s are the letter classes at s.

Let C be the W × N(a) incidence (v ↦ the two points of N(v) ∩ N(a)), A_N the induced adjacency on N(a) ∖ edge 0, and A_W the adjacency on W. Counting common neighbours of v ∈ W and a point z (λ/μ at the pair (v, z)) gives the **INT** identity

  A_W C = R := 2J − C(I + A_N)   (rows v ∈ W, columns z ∈ N(a)∖edge 0).

A_N is cubic: each z has the twin and the two star images, minus coincidences, which the encoding tracks. Apply INT to the six columns of P_s through the incidence X_s (W × P_s, X_s(v, h) = [π_s(v) = h]). The prism is cubic, and G3 gives row sums 1. This yields

  X_sᵀ A_W X_s = M |fibres| with M = 2J − I − P,

where P is the prism adjacency. P has eigenvalues 3, 1, 0, 0, −2, −2 (K3 ⊕ K2 sums), so M has eigenvalues 8, −2, −1, −1, 1, 1, with 8 on the all-ones vector. This agrees with 14 §7(a). k enters through G3 only, i.e. through (k−14).

### 3.2 The linear consequences reduce to CᵀC

Eliminate A_W by symmetry: (X_sᵀ A_W C) is computed two ways, from INT on the right and from the partition on the left. The difference is the matrix identity

  M X_sᵀ C = X_sᵀ R,

which, after substituting R and using X_s = C restricted to the prism columns, is

  [CᵀC, A_N] = 2(CᵀJ − JC) restricted to the prism block.

CᵀC (point-pair coincidence counts over W) is fixed to constants by Step A, Step B, B′ and C4 of notes 16 and 19. So the letter-class rows are linear combinations of rows already present.

### 3.3 Numerical check

Mode `lc` of `global_anchor.py` adds the 432 rows M X_sᵀ C − X_sᵀ R = 0 for both pairs at K = {01, 02}, in the option variables (36 columns: (a, z), (0, z), (1, z)). Two draws (seed 5):

| draw | vars | rows | GF(2) rank before / after | Q rank of A before / after | Q rank of [A b] before / after |
|---|---|---|---|---|---|
| 0 | 6050 | 384 + 432 | 210 / 210 | 219 / 219 | 219 / 219 |
| 1 | 6308 | 384 + 432 | 210 / 210 | 219 / 219 | 219 / 219 |

Rank added: 0, in agreement with §3.2. Status: EXPLORED.

### 3.4 The A_W information that is not linear

What survives §3.2 is integral. For each v ∈ W, the C-rows of its 8 W-neighbours are 0/1 vectors that sum to R(v, ·): an exact-cover condition. And λ, μ inside W give A_W² = (1 or 2) − CCᵀ entrywise off the diagonal. Mode `aw` encodes both as a second-stage MILP over the 870 flip-invariant A_W bits, given an integer one-point solution. It was never reached: the one-point MILP did not return an integer solution on any drawn star within 120 s (§6.3). Status: EXPLORED, inconclusive.

## 4. Task 2: the global count

Within one anchor, a count "Σ_{T} f_T" where each f_T is a sum of option variables with integer weights equals the corresponding combination of orbit, Step A and Step B rows, plus a constant. Its parity is therefore decided by the one-point GF(2) elimination. A global count must use more than one anchor, linked through shared far vertices.

`global_anchor.py` builds the one-point system at every even anchor 2e, e ∈ anchors. The odd anchors 2e+1 are the even ones read through ODD. For every pair of anchors (e1, e2) it adds cross links: for a far vertex v avoiding edges e1 and e2, the number of options at e1 that put a given point of edge e2 into Φ_{2e1}(v) equals the number at e2 that put the matching point of edge e1 into Φ_{2e2}(v). There are four link specs, (A,A), (B,B), (A,B'), (B,A'), which read the same adjacency bit from both ends (PIN-type identities, k-general).

| K | anchors | draws | vars | rows | links | GF(2) | rank |
|---|---|---|---|---|---|---|---|
| {01,02,03} (positive control) | 0 | 1 | 4,272–4,380 | 384 | 0 | inconsistent | 121 |
| {01,02,03} | all 7 | 1 | 64,398 | 4,368 | 1,680 | inconsistent | — |
| {01,02} | 0 | 6 | 5.6k–6.3k | 384 | 0 | 6 consistent | 210 |
| {01,02} | all 7 | 6 | 67k–72k | 4,368 | 1,680 | 6 consistent | 2,814–2,819 |

On the positive control the certificate is the 51 anchor-0 rows of Theorem P′ (orbit 27, Step A 12, Step B 12): even coefficients, right-hand side 63. That is the known certificate, rediscovered. At K = {01,02}, no parity count over the 14 anchors refutes any drawn star. Status: EXPLORED.

## 5. Task 3: two anchors at the ends of one kind-2 pair (K-degree 1)

K = {01}: anchors 0 and 2 (points of edges 0 and 1), linked as in §4.

| anchors | draws | vars | rows | links | GF(2) | rank |
|---|---|---|---|---|---|---|
| 0, 1 | 6 | ~17k | 848 | 80 | 6 consistent | 495–496 |
| all 7 | 6 | — | 4,368 | 1,680 | 6 consistent | 2,859–2,864 |

Both ends see only one saturated edge. Status: EXPLORED, no certificate.

## 6. Task 4: certificate search

### 6.1 GF(2)

Summarized in §4 and §5. The only inconsistent systems are the K-degree-3 positive control (by design) and, in note 19, draws that violate CROSS. `draw_stars` here enforces CROSS by construction (asserted).

### 6.2 LP relaxation and Farkas certificates

Anchor 0 with pins; capacity rows dropped (they are mod-2 only). Option variables in [0, 1] (implied by the orbit rows).

| K | draws | LP infeasible | LP feasible |
|---|---|---|---|
| ∅ | 8 + 3 | 3 + 2 | 5 + 1 |
| {01} | 8 + 4 | 2 + 1 | 6 + 3 |
| {01,02} | 8 + 6 + 10 | 5 + 5 + 7 | 3 + 1 + 3 |
| {01,02,03} | 3 | 1 | 2 |

The LP is feasible on the positive control. Its obstruction is mod 2, not linear over Q, so the LP should not catch it.

Mode `farkas` solves min ‖y‖₁ subject to Aᵀy ≥ 0, bᵀy = −1, which gives a sparse certificate for each infeasible draw:

- K = ∅, both infeasible draws (seed 3):
  - one draw: 2 rows (−2 · orbit + 1 · C4 with rhs 0);
  - the other: 1 row (a C4 row with right-hand side −1).
- K = {01}, one infeasible draw (seed 1): 1 row, a C4 row with right-hand side −1.
- K = {01,02}, five infeasible draws (seed 1): certificates with 165, 140, 123 and 96 rows (orbit, A, B, C4 families, non-uniform weights), and one 1-row C4 violation.

A C4 row with right-hand side −1 means the drawn star has, for some x, μ(x) = β⁻¹(x) and β(x) = μ'(x) together (rhs = 2 − 1 − 1 − 1). A real residual cannot have this, since the row counts something nonnegative. `draw_stars` does not exclude it. This star condition and its relatives are missing from the random star model.

The 96 to 165 row certificates at K = {01,02} depend on the non-twin parts of the stars, which are random. The table also shows LP-feasible draws at K = {01,02}. So no LP combination of these row families refutes K-degree 2 for every drawn star. Caveat: drawn stars form a superset of real stars. A certificate that also uses star constraints not encoded here is not excluded by this test.

The higher infeasibility rate at {01,02} (17 of 24, against 5 of 11 at ∅ and 3 of 12 at {01}) is suggestive. It is not a proof, and the certificates did not share a visible pattern.

### 6.3 MILP

- Anchor 0, integral, before filtering by LP:
  - {01,02}: 4 of 4 infeasible (0.2–0.4 s);
  - {01}: 3 of 3 time limit (60 s);
  - ∅: 1 infeasible, 1 time limit;
  - {01,02,03}: 1 time limit, 1 infeasible.
- Mode `lpmilp` (integer search only on LP-feasible draws, 40 s, seed 11):
  - {01,02}: 3 LP-feasible draws, 3 time limits;
  - {01}: 5 LP-feasible draws, 5 time limits;
  - ∅: 2, 2 time limits.

  These runs include the sleep-affected ones.
- Mode `aw` (120 s, seed 21): {01,02} 1 time limit, 1 infeasible; ∅ 1 time limit, 1 infeasible.

No integer one-point solution was obtained on any draw, and no draw was proved integer-infeasible after LP-feasibility. Status: EXPLORED, inconclusive.

## 6.4 Mandatory control screens (2026-10-28)

All through `run_child.py` under `caffeinate -i`, on the q0 cache `/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl` (363 involutions) or on `data/controls` (sha256-checked by the script). Every run exited 0.

| screen | result |
|---|---|
| `z2_nontwin_controls.py validate` | Γ₃ 27, Γ₄ 81, BvLS 243, Paley(9) 9 involutions: `check_system ok` on all; star rules 0 mismatches; Q(o,mate) = a(i→j) + a(j→i) on all 18 Paley(9) rows. The 3 Γ′ involutions of the cache are not part of `validate`. |
| `q0_screen.py` | the only FAIL lines are k = 14 rows (K14-degW-8, K14-stardeg-10) on BvLS, where k = 22: expected |
| `q0_s1_screen.py` | S1.F1, F2, ROW ok on 4,956 pairs; S1.SAT fails on all 4,947 m = 11 pairs (36 of 72 disjoint orbits of mass 1) and holds on the 9 m = 2 pairs; P′ TW/cache/card ok on 7,902 |
| `q0_line_screen.py` | CTC, INT, LINE, SPEC, TW ok on 131 controls |
| `screen_kdeg2.py` | λ 0 failures of 778,836; μ 0 of 7,749,078; triple-meet 0; S1 fails 599,832 of 1,199,664, all at m = 11, none at m = 2 |
| `screen_anchor4.py` | NOTWIN 0 of 38,958; FLIP5-24 missing 0; S1 failures only at m = 11 |
| `screen_pins.py` | §2.4: 0 failures |
| `screen_grid.py` | §1.4: G1, G2 0 failures on 3,349 grids; G3 fails on all 3,348 k = 22 grids |

Every k-general row holds on every control. Every row that uses k = 14 (S1, G3, the K14 rows) fails on the m = 11 controls. No certificate was found, so no certificate was tested against a control.

## 7. Why this direction does not close degree 2

1. Theorem P′ at degree 3 is a GF(2) certificate. It needs S1 (k = 14) on all three edges of T at one anchor. At degree 2, S1 fixes the letters on two edges of T; the third edge r is not saturated, and its letter is a free option in every orbit. The one-point GF(2) system is then consistent (notes 16 and 19, and §4 here with pins added).
2. Adding anchors adds cross links. Every link reads one adjacency bit from two places, so it is k-general. Parity information from k = 14 enters only through S1 at saturated edges. With K = {01,02} there are four saturated (anchor, edge) incidences, at points 0, 2, 4 and their twins. That does not produce an odd sum on the drawn stars.
3. The letter-class rows of A_W reduce linearly to CᵀC (§3.2), which the one-point rows already fix.
4. What remains is integral or star-level: the A_W exact cover (§3.4), the λ/μ structure inside W, and star constraints (such as the C4 sign condition of §6.2) that the random star model omits. None of them is a parity count. So a certificate in this direction must be either an integer-infeasibility proof over all stars, or a new k = 14 identity not of the form "S1 at a saturated edge".

This does not show that K-degree 2 is consistent. It shows that the linear and parity content of the present row families, with the k = 14 input of S1, does not exclude it on the drawn stars.

## 8. Status table

| item | state | evidence |
|---|---|---|
| hZ2 | PENDING | — |
| No vertex of K-degree 2 | PENDING | §7 |
| `Z2Q0Deg3.sB_oneK`, `noKDeg3`, `noInvolution_iff_kdeg2` | PROVED (choice-free), [propext, Quot.sound] | note 19 §1; not re-elaborated here |
| Grid lemma G1, G2 (k-general), G3 (k = 14) | hand proof, not formalized; screen EXPLORED | §1, `screen_grid.py` |
| #grids ≡ \|K\| (mod 2) | hand proof, not formalized | §1.2 |
| Pins, skeleton | hand proof; screen EXPLORED (0 failures) | §2.1–2.4, `screen_pins.py` |
| Deficit identities D1–D3 (k = 14 constants) | hand derivation; not screened separately | §2.3 |
| Letter-class rows ⊂ span of one-point rows | hand proof; numerical check EXPLORED | §3.2, §3.3 |
| GF(2) systems at K = {01,02}, {01} | EXPLORED, consistent on all draws | §4, §5 |
| LP / MILP / A_W completion | EXPLORED, inconclusive | §6 |
| Partial-graph star closure; LP and GF(2) on closed stars | EXPLORED: screen 0 failures; K = {01,02} LP-feasible and GF(2)-consistent at anchors 0, 1, 2 | §10 |

## 9. What to try next

1. **Close the star model.** Done in §10. The LP and parity tests on closed stars do not separate K-degree 2 from K-degree 1 or K = ∅. What remains open is integer feasibility on a closed star.
2. **Grids not through a.** G3 holds for every induced K3□K3 at k = 14, not only those through a. The t-images of a grid through a far vertex give a second saturation source that S1 does not cover. A grid that contains a K-edge cell and two far lines would give a new k = 14 row at points that are not saturated by S1. First count how many such grids the existing data force.
3. **Exact cover of R.** Encode §3.4 as a parity statement: for v ∈ W, the 8 W-neighbours partition the multiset R(v, ·). Its parity on the prism columns is a row in A_W ⊗ C that §3.2 does not see, because §3.2 only takes linear combinations after summing over v in a class.
4. **Integer search on a closed star**, with a longer budget than this Mac allows under the 280 s rule, if the user approves running it elsewhere. That would not be a SAT run, but it is a long run.

## 10. Follow-up: closing the star model (2026-10-28)

### 10.1 The partial graph

The stars μ_p, ν̃_p (p ∈ N(a)) fix every adjacency of the residual graph except the far–far pairs on four distinct matching edges:

- a ~ every point; x ~ x'; x ~ {x, y}; no other point adjacencies;
- {p,u} ~ {p,w} iff μ_p(u) = w;
- {p,u} ~ {p',w} iff ν̃_p(u) = w'.

When two far vertices share an edge, the bit is read from every shared point or edge, and the readings must agree (this is CROSS, §2.2). On this partial graph, with entries 1, 0 or unknown, every srg(v, k, 1, 2) satisfies the following, for each pair x ≠ y. Write c₁ for the number of common neighbours over known-1 entries, and c* for the number over entries that are 1 or unknown.

- c₁ ≤ 1 if x ~ y, and c₁ ≤ 2 otherwise.
- c* ≥ 1 if x ~ y, c* ≥ 2 if x ≁ y, and c* ≥ 1 if the pair is unknown.
- Degrees satisfy d₁ ≤ k ≤ d*.

All of these are k-general.

Screen, `star_close.py screen` on the 363 control involutions (354 with m = 11, 9 with m = 2):

- every violation family is 0;
- 0 read conflicts;
- all 5,919,024 known far–far entries equal the real adjacency X.

Status: EXPLORED (screen).

`star_close.py close` draws stars as `draw_stars` does. It then repairs the non-twin parts of the even stars by local search (re-pairing two non-twin pairs of one star; the odd stars follow by flip) until there are 0 violations. A draw starts with 4 to 32 violations, and the repair takes under 100 moves. The 120 draws checked (K = {01,02}, {01}, ∅, 40 each, seed 3, all 7 anchors) were counted for negative one-point right-hand sides, such as the C4 rows of §6.2. Before closure 33 draws had one; after closure none did.

### 10.2 Results on closed stars

Anchor 0, LP (seed 7, 20 draws per K):

| K | LP feasible | LP infeasible | empty orbit after pins |
|---|---|---|---|
| ∅ | 15 | 5 | 0 |
| {01} | 14 | 6 | 0 |
| {01,02} | 13 | 5 | 2 |
| {01,02,03} | 5 | 3 | 12 |

LP infeasibility of about 25% persists at every K. It is a property of the stars, not of K-degree 2.

Anchors 0, 1, 2 (both ends of both kind-2 pairs at K = {01,02}), with cross links. A draw goes on to the joint LP only if each of the three single-anchor LPs is feasible.

| K | draws | fail a single-anchor LP | empty orbit | joint LP feasible | joint LP infeasible | undecided (100 s) |
|---|---|---|---|---|---|---|
| {01,02} | 12 | 7 | 2 | 3 | 0 | 0 |
| {01} | 12 | 8 | 0 | 4 | 0 | 0 |
| ∅ | 12 | 5 | 0 | 4 | 1 | 2 |

GF(2), anchors 0, 1, 2, closed stars (seed 9):

- K = {01,02}: 6 of 6 consistent, rank 811–812.
- K = {01,02,03}: 4 of 4 inconsistent, with the 51-row certificate of Theorem P′. The other 2 had an empty orbit after the pins.

The joint LP over all 7 anchors (about 70k variables) did not finish within 150 s. An integer search at anchor 0, on a closed star whose 3-anchor joint LP is feasible (K = {01,02}), hit its 230 s limit undecided.

### 10.3 Reading

On closed stars, neither a linear (Farkas) combination nor a parity combination of the row families of this note refutes K = {01,02}. This holds at one anchor and at the three anchors at the ends of the kind-2 pairs. The per-star LP verdicts of §6.2 came from star data that a real residual cannot have, and they do not depend on K. The caveat of §6.2 still applies: closed stars satisfy the partial-graph conditions, which are necessary but not sufficient. A certificate must therefore use integrality (the option variables are 0/1) or new k = 14 information. The present rows, read linearly or mod 2, do not contain it. Status: EXPLORED.

## Files

- `scripts/z2_q0_global/global_anchor.py`: modes `pinrate`, `gf2`, `lc`, `lp`, `milp`, `lpmilp`, `farkas`, `aw`. Usage `python3 -I global_anchor.py MODE KSPEC ANCHORS NCASES SEED [TLIM]`.
- `scripts/z2_q0_global/screen_pins.py`: §2.4.
- `scripts/z2_q0_global/screen_grid.py`: §1.4.
- `scripts/z2_q0_global/star_close.py`: §10 (modes `screen`, `close` with `lp`, `lp7`, `gf2`, `farkas`, `none`; `MILP_ANCHOR0=SECONDS` adds the anchor-0 integer search).
