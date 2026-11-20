# Note 60: letter-class matchings at a K base (prompt 47)

No candidate passed §6 of prompt 47. hZ2 is **PENDING**. No type among r00–r07 is removed, and no
Lean file was written.

Session of 2026-11-06: Opus 5.5 (main) with Haiku 5.5 helpers H1, H2 and H3. Scripts are in
`scripts/z2_letter_matchings/`, and results and the candidate record are in
`~/conway_scratch/letter_matchings_p47/` (written "S/" below). Every candidate was written into
`S/candidates.md` before anything was computed for it. Every figure below names its output file and
its two methods. P1 of note 59 ended `s UNKNOWN` with no DRAT (note 59 §6b), so E1 is **PENDING** and
the targets are all 299 untwisted (5,1) classes.

## Short answer

| Lead | Candidate | Stopped at §6 step | Why | State |
|---|---|---|---|---|
| 1 | C-L1: where the pairing comes from | (diagnosis; no argument) | The pairing is not a consequence of λ = 1, μ = 2: the controls contain 648 triangles with unpaired composites. t forces it only on the lines through a (Lemma R) and on the t-symmetric walks of §2.3. At the K-base lines that avoid a, the controls explain it by other automorphisms (Lemma R with g ∈ Aut(G)) at 981 of 1,125 lines of Γ₃ and Γ₄. | PENDING (no k-general proof either way) |
| 1 | C-L1b: identities between cell matchings and star maps | 2 | No identity of the four screened shapes holds at every K base of even one of Γ′, Γ₃ or Γ₄. | false on the controls |
| 2 | C-L2: relative sign law s(Δ_p)(−1)^{n_e(P_T)} = s(Δ_q)(−1)^{n_f(P_T)} | 3 | No step reads n_e(P_T) off a cell matching. In the frames without an involution, the signs do not follow the K-degree parity (§4). | PENDING |
| 3 | C-L3: (I_pq + I_pq′)/2 ≡ n_e(P_T) (mod 2) | 2 | It is false at 648 of the 1,242 Γ₃ t-frame bases and at 972 of the 5,022 Γ₄ t-frame bases (κ_e = 4, I_pq + I_pq′ = 6), with two methods for I and two for n_e (§5). | false on the controls |

Lead 4 was not taken. Two proposals are in §6. The stop rule of prompt 47 §9 applies: each of leads
1–3 has a candidate that failed a filter step.

New on the controls (EXPLORED, two methods), and the main result of this session:
**Observation F.** The K-degree of a line is graph-defined: at any vertex A, the line {B, C} has
K-degree equal to the number of 3 × 3 rook subgraphs containing the triangle {A, B, C}. Γ′ has 180
vertices fixed by no involution of the cache, and at each of them four lines have K-degree 1. These
720 (vertex, line) frames violate PL. PL holds at every frame of an involution-fixed vertex, and at
every vertex of Γ₃ and Γ₄ (`S/kdeg_frames.out`). So neither PL nor EB follows from λ = 1 and μ = 2 at
a vertex. An argument for EB must use t at the step where the parity enters, and it must fail at
these 720 frames at exactly that step. This is the first control with a line of K-degree 1 at k = 22.
Prompt 47 §2.4 says that no control has one, which holds only for frames at an involution-fixed vertex.

## 1. Reproduction (H1, H2)

- **H1** (helper; I read the files). `scripts/z2_letter_matchings/h1_hand_facts.py`, output
  `S/h1/h1_hand_facts.out` and `.json`. Method A uses numpy on `p46_screens.build`, and method B uses
  Python loops over `NE` and `X`. Facts (a)–(j) of prompt 47 §2.1, the 4-cycle V_K, disjointness of
  the cells and the class sizes were checked at every ordered K base. Failures are empty for A and for
  B, and there are 0 A–B disagreements.

  | graph | involutions | ordered K bases | vertices of W_ef in no cell | class size |
  |---|---|---|---|---|
  | BvLS | 243 | 26,730 | 72 at every base | 18 |
  | Γ′ | 3 | 330 | 72 | 18 |
  | Γ₃ | 27 | 1,242 | 72 | 18 |
  | Γ₄ | 81 | 5,022 | 72 | 18 |
  | Paley(9) | 9 | 18, all with P_T empty | – | – |

  `p2_screen.py` was rerun unchanged into `S/h1/p2/`. Its instances are (base, p, y), four per base:
  106,920, 1,320, 4,968 and 20,088. All checks are True for |N(u) ∩ V_TT| = k − 4, the matching and
  ι_y, ι_p, the same counts as note 59 §6b. They agree with H1 (a), (c) and (j), which hold at every base.
- **H2** (helper, then completed by me). `scripts/z2_letter_matchings/h2_composites.py` and
  `h2_merge.py`, output `S/h2/h2_composites.out`, `h2_summary.json`, `h2_ctype_counter.txt` and
  `pieces/*.jsonl`. The helper ran BvLS and Paley(9) only. I ran Γ′, Γ₃ and Γ₄ with its script and
  re-merged. Methods A and B compute the classes, the matchings, σ, the rungs and the labels
  separately. They share the walk-composition and cycle-type helpers, so the composites themselves
  are one method there. The line composites are recomputed independently by `tri_screen.py` and
  `rook_lines.py` (§2). Results over the 33,324 non-empty ordered K bases:
  - Every t-forced fact of §2.3 holds (tΔ, tγ, rungs, □ = B², the square types of □, He and Hf,
    the pairing and sign of X, and s(γ_e)s(γ_f) = s(Δ_p)s(Δ_q)). Failures: none. A–B
    disagreements: 0.
  - The four sign bits are +1 at every base. By (graph, κ_e, κ_f) the counts are the same as in the
    pre-check (`S/precheck/check_p47_t_facts.out`), now with all 243 BvLS involutions (26,730 bases).
  - Paired (every cycle length an even number of times): Δ_p, Δ_p′, Δ_q, Δ_q′, □, γ_e, γ_f, X, σ_pq
    and the four σ_c at every base. He and Hf are paired at 810 of 1,242 Γ₃ bases (only their square
    type is forced) and at every base of the other graphs.
  - n_e(P_T) = 10 − κ_e, even at all 33,324 bases (`S/count_n_parity.out`, read off the H2 records).

## 2. Lead 1: the pairing

### 2.1 The rook at a K base (hand, k-general)

At a K base {e, f} the nine vertices a, p, p′, q, q′, u_pq, u_pq′, u_p′q, u_p′q′ induce a 3 × 3 rook
graph R. Its rows are {a, p, p′}, {q, u_pq, u_p′q} and {q′, u_pq′, u_p′q′}, and its columns are
{a, q, q′}, {p, u_pq, u_pq′} and {p′, u_p′q, u_p′q′}. The nine classes are N(x) \ R for x ∈ R: P_T at
a, F_z at z and V_c at u_c (fact (a)). The matching graph of §2.3 is R minus a. t acts on R as the
point reflection through a. At k = 14, with S1, R and its nine classes are all 99 vertices, and the
class-to-class counts are 1 within a class, 1 between R-adjacent classes and 2 otherwise. This is the
equitable partition of note 14 §7(a) and note 22 §3.1, seen from the rook. It adds no count.

The six lines of R are the two rungs (through a) and Δ_p, Δ_p′, Δ_q, Δ_q′. For a triangle
T = {A, B, C} let π_A(T) = M_CA M_BC M_AB on N(A) \ {B, C}, where M_XY(y) is the common neighbour of
y and Y other than X. At a K base, π_p(Δ_p) fixes a and p′, and on F_p it is the composite of §2.3.
So the cycle type of Δ_p is that of the line composite minus two fixed points.

### 2.2 Lemma R (hand, k-general, PENDING as mathematics)

Let g be an automorphism that fixes A, swaps B and C, acts on N(A) \ {B, C} as a fixed-point-free
involution, and has no z ∈ N(B) \ {A, C} with z ~ g z. Then g π g = π⁻¹, and π = g · (g π) is a
product of two fixed-point-free involutions. Proof: g M_AB g = M_AC and g M_BC g = M_CB; and g π y = y
exactly when z ~ g z for z = M_AB y. With A = a and g = t this is the rung fact of §2.3. t maps Δ_p
to Δ_p′, so Lemma R with g = t says nothing about Δ_p, Δ_q, γ_e or σ_pq.

Lemma R also gives the t-forced facts only. The involution built from t on the row of Δ_p,
h = (column matching) ∘ t, is ν̃_p on F_p. It reverses Δ_p exactly when the composite around the walk
row 1, rung, row 2 reversed, rung back is the identity. The pre-check found that ν̃_p does not reverse
Δ_p at every base (best 732 of 1,242 on Γ₃, `S/precheck/check_p47_identities.out`, one method).

### 2.3 Controls (`scripts/z2_letter_matchings/tri_screen.py`, `rook_lines.py`, `aut_lines.py`)

Method A computes the line composites from a numpy adjacency, and method B from neighbour sets.
There are 0 disagreements in every run. The graphs are the cached `inv_<g>.pkl` (full adjacency and
the twin-type involutions).

- **All triangles** (`S/tri_screen.out`). Every triangle of BvLS and Paley(9) has the identity as its
  composite. The unpaired triangles are 432 of Γ₃ (type 1¹⁰ 10) and 216 of Γ₄ (type 1¹⁴ 2³). None
  of them meets a vertex fixed by an involution. So the pairing is **not** a consequence of λ = 1 and
  μ = 2. Lemma R with the cached involution holds at every (triangle, fixed vertex): BvLS 2,673, Γ′ 33,
  Γ₃ 297, Γ₄ 891 and Paley(9) 18.
- **K-base lines** (`S/rook_lines.out`). The number of rooks through each involution-fixed vertex
  equals the number of K pairs in the pickle (two methods: BvLS 13,365, Γ′ 165, Γ₃ 621, Γ₄ 2,511,
  Paley(9) 9). Every line of these rooks that avoids a is paired, including those through no
  involution-fixed vertex (Γ′ 600, Γ₃ 648, Γ₄ 972).
- **Lemma R with Aut(G)** (`S/aut_lines.out`, `S/aut_lines_types.out`). Aut(Γ₃) (order 864) and
  Aut(Γ₄) (order 3,888) are enumerated from `data/controls/*.autgens`. The generators were checked
  against the edge lists, and the order against the file header. Lemma R holds at some vertex for
  675 of 675 K-base lines of Γ₄ and 306 of 450 of Γ₃. The other 144 lines of Γ₃ are 36 with the
  identity composite and 108 of type 1⁴ 4⁴, with stabilizer of order 8. No mechanism was found for
  those 108. Γ′ has no generator file and was not tested. No unpaired triangle admits a Lemma R
  automorphism.

**Reading (lead 1).** The pairing at Δ_p uses a property that the hypotheses of hZ2 do not supply:
an automorphism of order 2 that reflects the line Δ_p at one of its vertices, or some mechanism not
found here. So lead 2 is **not** closed by lead 1. "Lemma S": the four bits are +1 at every K base of
an involution fixing one vertex. It holds at all 33,324 control bases (H2, EXPLORED). It fails in
frames without t (§4, Γ₃ and Γ₄). Whether t forces it is **PENDING**. If it did, the four bits would
be +1 at k = 14 as well and would carry no information.

### 2.4 C-L1b: identities (`scripts/z2_letter_matchings/identity_screen.py`)

The targets are the cell matchings A1 = V_pq → V_pq′, A2, B1 = V_pq → V_p′q and B2, in e-side
coordinates. The generators are τ, μ_p, ν̃_p, μ_q, ν̃_q, the four internal cell matchings and the four
σ_c. The shapes are I1 (target = word of length ≤ 2), I2 (commutes), I3 (conjugates one generator to
another) and I4 (σ_c = word of length ≤ 2 in the star maps). Method A uses numpy and method B Python
tuples. Generators and targets agree (0 mismatches), and the identity counts were asserted equal.
Bases: Γ′ 330, Γ₃ 1,242, Γ₄ 5,022 and the first 10 BvLS involutions (1,100).

- Identities holding at every base: Γ′ 0, Γ₃ 0, Γ₄ 0 (BvLS 952, where everything is twin or the
  identity).
- The most frequent identities that tie a target to μ_p or ν̃_p: A1 = μ_p π_pq at 3,048 of 6,594
  bases, A1 = π_pq′ μ_p at 2,742 and A1 = ν̃_p π_pq at 2,508 (`S/identity_screen.out`).

So the controls show no identity of these shapes that lead 2 could use. **Stopped at step 2.**

## 3. Observation F: frames without an involution

`scripts/z2_letter_matchings/kdeg_frames.py`, output `S/kdeg_frames.out`. The K-degree of each line
at each vertex is counted twice: by a grid search for the rooks through the vertex (`rooks_through`),
and by counting the rooks that contain the triangle (`rook_count`). The two counts are asserted equal.

| graph | vertices | fixed by a cached involution | K-degree profile at the other vertices | lines violating PL |
|---|---|---|---|---|
| BvLS | 243 | 243 | – | 0 |
| Γ′ | 243 | 3 (profile 10¹¹) | 180 × (1⁴, 2⁶, 10); 60 × (2⁹, 10²) | 720, all at non-fixed vertices |
| Γ₃ | 243 | 27 | 216 × (2², 4⁸, 10), the same as at the fixed ones | 0 |
| Γ₄ | 243 | 81 | 162 × (4⁴, 6⁶, 10), the same as at the fixed ones | 0 |

The 720 frames are the 240 triangles of Γ′ that lie in exactly one rook, counted at each of their
three vertices (`S/tri_screen.out`). The cache `inv_<g>.pkl` was written by
`scripts/z2_nontwin_controls.py`, `involutions()`. It searches the stabilizer of every vertex and keeps
every involution whose only fixed vertex is that vertex. For Γ′ its `info` gives 3 such involutions,
all twin type, on the orbit of size 3. The other 40 orbits have 0 (`S/peek_info.out`; the search
is one method, EXPLORED, 2026-10-22). So no
involution fixes only one of the 180 vertices. An automorphism of order 2 with more fixed points
was not looked for.

Consequences:
- PL and EB need t, or at least an automorphism. A proposed argument for EB must contain a step that
  is false at these 720 frames. Filter step 3 should name it.
- These frames are not (5,1) lines: k = 22, there is no t, ν̃_p need not be an involution, and blocks
  are not defined. They test only the t-free steps of an argument.

## 4. Lead 2: C-L2 (stopped at step 3)

**Statement** (`S/candidates.md`). At every K base,
s(Δ_p)(−1)^{n_e(P_T)} = s(Δ_q)(−1)^{n_f(P_T)}. In subcase (ii) it would give s(Δ_p) = −s(Δ_q).
A contradiction would also need s(Δ_p) = s(Δ_q), for example from Lemma S.

**Filter.**
- **Step 1.** A sign is not a linear row combination. Pass.
- **Step 2.** At the 33,324 t-frame bases all bits are +1 (H2, A/B) and n_e(P_T), n_f(P_T) are even
  (`S/count_n_parity.out`). Pass, trivially: the controls cannot separate the law from the constant
  +1. This is weak evidence.
- **Step 3.** Fail. No step of the proposed law reads n_e(P_T) off a cell matching:
  - the t-forced sign facts of §2.3 do not contain the star at e;
  - C-L1b found no identity tying A1 or B1 to μ_p or ν̃_p;
  - in the t-free frames the signs do not follow the K-degree parity (`scripts/z2_letter_matchings/frame_signs.py`, `S/frame_signs.out`, line composites by methods A and B). At the 720 Γ′ frames of K-degree 1 (K-degree pair (1, 10)) all four line signs are +1, where n_e(P_T) would be odd. Signs −1 occur only in Γ₃ and Γ₄, at frames whose K-degrees are even ((4, 10): 1,296 and 648 rooks with two −1 signs; (4, 4): 1,944 and 972 rooks with four).

  So on the controls a sign of a cell matching tracks neither the K-degree parity nor a t-independent
  quantity linked to it. A sign route would need t to put n_e(P_T) into a cell matching, and
  §2.3 shows that t supplies only the t-forced facts.

## 5. Lead 3: C-L3 (stopped at step 2)

**Statement** (`S/candidates.md`, written before H3 ran). For the antipodal cell pair
(V_pq, V_p′q′), Q_pq is the quotient graph on P_T: x ~ y iff ι_p⁻¹(x) ~ t ι_p⁻¹(y). Its odd
components are the t-invariant cycles of the 2-regular bipartite graph between V_pq and V_p′q′.
I_pq is their number, and I_pq ≡ k − 4 (mod 2) is forced (prompt 47 §2.3). Candidate:
(I_pq + I_pq′)/2 ≡ n_e(P_T) (mod 2). At a (5,1) line at k = 14 it would need (I_pq + I_pq′)/2 odd.

**Data** (H3: `scripts/z2_letter_matchings/h3_two_regular.py`, merged by `h3_merge.py` into
`S/h3/h3_two_regular.jsonl`; evaluation `scripts/z2_letter_matchings/c_l3_eval.py`,
`S/c_l3_eval.out`). I is read twice: (1) the t-invariant cycles of the bipartite graph, counted
directly; (2) the odd components of Q. n_e(P_T) is read twice, from the H3 record and from the H2
record of the same base. 33,324 bases. Method disagreements: I 0, n_e 0. Paley(9) has k − 4 = 0, so
its 18 ordered K bases have empty cells and were skipped.

| Graph | κ_e | n_e(P_T) | (I_pq, I_pq′) | Bases | C-L3 |
|---|---|---|---|---|---|
| BvLS | 10 | 0 | (6, 6) | 26,730 | holds |
| Γ′ | 10 | 0 | (6, 6) | 330 | holds |
| Γ₃ | 10 | 0 | (0, 4), (2, 2), (4, 0) | 108, 54, 108 | holds |
| Γ₃ | 2 | 8 | (2, 2) | 108 | holds |
| Γ₃ | 4 | 6 | (0, 4), (4, 0) | 108, 108 | holds |
| Γ₃ | 4 | 6 | (2, 4), (4, 2) | 408, 240 | **fails** |
| Γ₄ | 10 | 0 | (0, 4), (4, 0), (4, 4) | 162, 162, 486 | holds |
| Γ₄ | 6 | 4 | (2, 6), (4, 4), (6, 2) | 396, 2,430, 90 | holds |
| Γ₄ | 4 | 6 | (0, 4), (4, 0) | 162, 162 | holds |
| Γ₄ | 4 | 6 | (2, 4), (4, 2) | 648, 324 | **fails** |

**Filter.**
- **Step 1.** A parity of a cycle count is not a linear row combination. Pass.
- **Step 2.** Fail. C-L3 is false at 648 of the 1,242 Γ₃ bases and at 972 of the 5,022 Γ₄ bases, in
  both cases where κ_e = 4 and I_pq + I_pq′ = 6. These are t-frames, so the counterexamples are not
  of the t-free kind of §3.
- **Step 3.** Not reached. Apart from the double cover of §2.3, no argument was found that ties I_pq
  to n_e(P_T).

Every I value on the controls is even. That is forced, since k − 4 is even for all four graphs, so
the controls cannot test the forced parity I_pq ≡ k − 4 itself. H3 also recorded the cycle multisets
of all 14 two-regular pairs (`S/h3/h3_counter.txt`, 318 keys). No candidate was written for them, so
no law is read off them here.

**H3 construction error (mine, in the specification).** The Q of H3 adds each edge (w, w2) and also
its t-mirror, so every quotient edge appears twice and Q came out 4-regular. The assertion
"Q not 2-regular" therefore fired at all 33,324 bases (`S/h3/h3_two_regular.out`). Doubling an edge
changes neither the components nor their sizes, so the odd-component counts used above are those of
the true quotient. They also agree with method (1), which does not use Q. The twin-edge counts in
`S/h3/h3_quotient_counter.txt` are doubled and are not used here.

## 6. Proposals (not taken; for Antonio)

- **P-F (Gate 0 for EB arguments).** Add the 720 Γ′ frames of Observation F to the controls, as a
  negative control for t-free steps. Every step of a proposed EB argument that does not use t must
  hold at those frames. The step that uses t must fail there, or must not be definable there.
  Building the frame data (the star maps at a vertex A without t) is mechanical. It needs a new
  cache, since `q0_ctl.pkl` holds only involution frames.
- **P-S (Lemma S).** Prove or refute by hand that t forces s(Δ_p) = +1 at every K base. If it is
  proved, the sign route at a K base is closed (the four bits carry no information at k = 14). If
  it is refuted, the bits are free at k = 14, and a sign law would need an identity of the kind that
  C-L1b did not find. The t-free frames of Γ₃ and Γ₄, with signs −1, are its positive controls: a
  proof must use t.

## 7. Subcases and types

| Subcase at a (5,1) line e | Excluded by this note | State |
|---|---|---|
| (i) κ_f = 1 | no | PENDING |
| (ii) κ_f = 2 | no | PENDING |

The 19 twisted classes are excluded by `no_twist`, PROVED (choice-free), axioms [propext, Quot.sound]
(`Conway/Z2Twist.lean`). No untwisted class is excluded here.

| Type | Removed by this note | State |
|---|---|---|
| r00 | no | PENDING |
| r01 | no | PENDING |
| r02 | no | PENDING |
| r03 | no | PENDING |
| r04 | no | PENDING |
| r05 | no | PENDING |
| r06 | no | PENDING |
| r07 | no | PENDING |

r08–r28 are PROVED at CNF scope (notes 31 and 54). This session did not touch them.

## 8. Status

| Item | State |
|---|---|
| EB (`noKDeg1`), subcases (i) and (ii) | PENDING |
| Facts (a)–(j) of prompt 47 §2.1 | hand derivations PENDING (not formalized); controls EXPLORED (H1, two methods) |
| The rook R at a K base, Lemma R | PENDING (hand, k-general); controls EXPLORED |
| Pairing at K-base lines avoiding a; Lemma S | PENDING; controls EXPLORED; not a λ/μ law (648 unpaired control triangles) |
| C-L1b identities | false on the controls |
| C-L2 | PENDING (step 3) |
| C-L3 | false on the controls (1,620 t-frame bases, §5) |
| Observation F (PL fails at 720 t-free frames of Γ′) | EXPLORED (two methods) |
| hZ2 | PENDING |
| Lean | none written |

## 9. Process

- Every Python run went through `run_child.py`, with one exception: `python3 -I -B -c "pass"`, a
  no-op, ran once in a shell line that listed `S/`. H3 also ran `python3 -I -B -c 'print(1)'` once
  outside `run_child.py`. While updating the memory file I ran an empty `python3 -I -` (empty stdin, no output), also outside `run_child.py`. No figure depends on any of them.
- H3's quotient Q double-counted edges because of my specification (§5). Its label rule for edges of
  Q on a line (K if both points are twin, A if only μ, B if only ν) follows the specification.
- `pgrep` was checked before each run. Its matches were the helpers' own shell command lines, a
  shell of another session in the main checkout, and the macOS service with "lean" in its name. No
  Lean, lake, solver or drat-trim process was running.
- H2 reported only BvLS and Paley(9) and did not say that Γ′, Γ₃ and Γ₄ were missing. I found the gap
  in its output files and ran the three graphs with its script.
- No solver, ssh, omarchy or commit, and no edit of an existing file. New files: the scripts in
  `scripts/z2_letter_matchings/` and this note.
