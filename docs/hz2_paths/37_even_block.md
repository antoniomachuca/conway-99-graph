# Path 37. The even-block law: local exact search (prompt 31)

Date: 2026-10-30. Branch feat/hz2-cube-and-conquer (worktree `.worktrees/hz2-cubes`). Prompt 31,
one research agent. Builds on note 36 §3. §7–§10 follow the amendment
`prompt_31b_amendment.md` (prompt 31b), which drops the Kissat pipeline of §1–§3.

Tools, as allowed by prompt 31 §2 and prompt 31b §1.2:
- Kissat 4.0.4 (`/opt/homebrew/bin/kissat`) and drat-trim (`~/conway_scratch/tools/drat-trim`),
  at `nice -n 10`, one run at a time, 20 min and 8 GiB per run (§1–§3);
- scipy 1.18.1 (HiGHS through `scipy.optimize.linprog` and `scipy.optimize.milp`), at
  `nice -n 10` under `caffeinate -i`, one run at a time, 30 min per MILP and 8 GiB (§7);
- files in `~/conway_scratch/even_block_20261030`, DRAT files of runs without a verdict deleted;
- Python screens through `scripts/z2_q0_parity/run_child.py` (`nice 19`, kill at 280 s).

No ssh and no omarchy. Nothing here uses odd eigenlattices, discriminant groups, 7-adic or det-N
arguments, tight frames or lattice embeddings.

Status of hZ2: **PENDING**. Status of the even-block law: **PENDING**.

## Short answer

Final, written under the stopping rule of prompt 31b §4 after §7–§10. The interim answer of the
checkpoint is kept in §5.

1. The even-block law is not proved and stays **PENDING**. **None of r00–r07 is removed.** hZ2
   stays **PENDING**.
2. New Lean result: the twisted-edge lemma `Z2Twist.no_twist` (§7.5), **PROVED (choice-free)**,
   axioms [propext, Quot.sound]. It is k-general and needs only flip84-invariance. It removes 19
   of the 318 classes of (5,1) stars at K-degree 1 (46,080 of 824,064 stars). It excludes no
   block pattern on its own.
3. Integer step of note 22 (§7), with the Kissat pipeline dropped:
   - Controls, run first: the P′ certificate is found by GF(2) elimination in all 11 negative
     systems, and the Γ₃ (k = 22) plug-in violates 0 of 1,072 rows. The Paley(9) control is
     vacuous at m = 2.
   - Solver control: HiGHS reached its 30-min limit with no primal solution on a known-feasible
     Γ₃ system. So a time limit carries no information.
   - One anchor, all 318 classes: GF(2) is consistent everywhere. The LP is infeasible exactly on
     the 19 twisted classes and feasible on the other 299.
   - Two anchors, e = 0 and f = 1, with one random admissible star at f per class and
     subcase: 598 systems. GF(2) is consistent and the LP feasible in all of them.
   - One-point MILP, 30 min each, on a reasoned sample of five one-anchor classes and two
     two-anchor systems. All seven reached the time limit with no integer point and no
     infeasibility proof. By the solver control this carries no information. The A_W stage was
     not reached.
4. Lead C (§9): I found no pairing of the non-K edges at e. The partner facts of §9.1 restate the
   law as N_W ≡ 2f_e (mod 4) without proving it.
   - Fix(μ_p ν̃_p) is τ-closed at all 3,912 control anchors. It is not τ-closed on 113 of the 299
     LP-feasible classes, and I know no proof that it must be.
   - No control anchor carries an A or B label.
5. Lead D (§10): no proof. C₃ with Z = ∅ is consistent at the orientation level. Excluding it
   needs an input that is not known, for instance a mod-4 law at κ_e = z_e = 0.
6. §2 of the amendment, CryptoMiniSat with Gauss-Jordan, was not run (§8). The local SAT route
   stays dropped.

Under §4 of the amendment the experiment stops here. No new lead is started without Antonio's
approval. The full four-state table is §6.

## 1. Encoder (`scripts/z2_even_block/`, EXPLORED tool)

`local_cnf.py OUT_STEM M FAMILIES KSPEC` writes a CNF and a tag file (one tag per row, every
clause labelled by its row). It is k-parametric (k = 2m).

- **Unknowns.** One variable per t-orbit of far–far pairs, X(v, tv) = 0. At m = 7 that is 1,722
  bits. μ_p and ν̃_p are not drawn; they are X bits like the others.
- **Families.**
  - PT (point z, far v): #{w ∈ star(z), w ≠ v : w ~ v} = 2 − [z ∈ v] − [z′ ∈ v]. This contains
    |Φ_p(v)| = 2, the star matchings μ_p and ν̃_p, Step B, and the A_W exact cover of note 22
    §3.4.
  - LM:e (far v, w over E_e): #{u : u ~ v, u ~ w} + X(v, w) = 2 − |v ∩ w|, summed over all 82
    other far u, with the products X(u, v) X(u, w) as AND variables. It contains the Step A rows
    (Φ_p is a bijection of W onto the non-μ pairs), C4 and the partner rows (v, tv).
  - LMX:e:f: the same for v over E_e and w over E_f.
  - G:i:j: the grid of {i, j}. G1 (k-general): a far vertex meeting E_i ∪ E_j in one point sees
    no cell. G3: at k = 14 each far vertex avoiding E_i ∪ E_j sees exactly one cell (S1); at
    k ≠ 14 the number of t-orbits seeing no cell is (k − 4)(k − 14)/4.
  - BLK:e (k = 14): `noBlockUnion3` at the point 2e: every 3-set of the other edges has a μ- or
    ν-link to its complement.
  - P2:z (added after the first negative-control run, redundant): for far v with d = 2 at z,
    exactly one product X(w1, v) X(w2, v) with w1, w2 ∈ star(z) is 1 (P2E), and
    X(w1, v) = Σ_{w2} X(w1, v) X(w2, v) (P2L). These are note 22's option rows written in
    products.
  - K: kind2(i, j) = X({2i,2j},{2i,2j+1}) ∧ X({2i,2j},{2i+1,2j}), as units (i-j) or a binary
    clause (!i-j).
- **Cardinality.** Direct clauses for at most 13 literals and d ≤ 2, otherwise a sequential
  counter defined in both directions.
- **Other tools.**
  - `control_check.py` puts a control's X into every variable and evaluates every clause.
  - `run_sat.py` runs Kissat and, on UNSAT, drat-trim `-c`. A verdict counts as VERIFIED only if
    the result line (carriage returns removed) is `s VERIFIED` and the exit code is 0.
  - `core_rows.py` reads a core as rows; `subsys.py` cuts a sub-system by row tags;
    `model_check.py` reads a model; `gf2_rows.py` reads the rows mod 2.

## 2. Controls

### 2.1 Positive controls (plug-in, every clause evaluated)

Control cache: `~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl` (note 16; 363 involutions with one
fixed vertex: Paley(9) 9, Γ′ 3, Γ₃ 27, Γ₄ 81, BvLS 243; Γ₃ and Γ₄ from
`scripts/z2_nontwin_controls.py`). E = an edge of minimal positive K-degree, F its smallest
K-neighbour, unless stated.

| control | m | involutions | families | violated clauses |
|---|---|---|---|---|
| Paley(9) | 2 | 9 of 9 | PT, DEG, LM:0, LM:1, LMX:0:1, G:0:1, K | 0 |
| Γ₃ | 11 | 27 of 27 | PT, LM:E, LM:F, G:E:F, K | 0 |
| Γ′ | 11 | 3 of 3 | same | 0 |
| Γ₄ | 11 | 81 of 81 | same | 0 |
| Γ₄ | 11 | 4 (0–3) | PT, DEG, LM:E, LM:F, LMX:E:F, G:E:F, K (1,397,024 variables) | 0 |
| BvLS | 11 | 6 (0–5) | same | 0 |
| Γ₃, Γ₄, BvLS, Γ′ | 11 | 2–3 each | PT, P2:0, P2:4, LM:E, G:E:F, K | 0 |
| Γ₃ inv 0, E = 2, F = 3 | 11 | 1 | PT, DEG, LM:2, LM:3, LMX:2:3, G:2:3, K | 0 |
| same with the k = 14 form of G3 | 11 | 1 | + exactly one cell | 36 G3 rows fail |

The last line is the required failure: (22 − 4)(22 − 14)/2 = 72 vertices, 36 t-orbits, see no
cell at k = 22. Flip and X(v, tv) mismatches: 0 in every case.

Solver run: `paley_m2.cnf` (Paley(9), m = 2, K-degree 1; 4 variables, 19 clauses) is
`s SATISFIABLE` in 1.1 s, and the model is the Paley(9) adjacency.

### 2.2 Negative control (K-degree 3 at the anchor, k = 14): not reproduced

The control must be UNSAT by Theorem P′. Both CNFs have the K units 0-1, 0-2, 0-3.

| CNF | content | variables / clauses | Kissat 4.0.4 | wall | DRAT |
|---|---|---|---|---|---|
| `neg_deg3` | PT, LM:0, G:0:1, G:0:2, G:0:3 | 30,157 / 209,976 | `s UNKNOWN` | 1200.1 s | deleted |
| `neg_deg3_T` | T-local cut of the same, 294 rows: PT 156, G1 60, G3 60, LM 15, K 3 | 30,157 / 38,967 | `s UNKNOWN` | 1201.0 s | deleted |

sha256: `neg_deg3.cnf` 736f03cf…f470, `neg_deg3_T.cnf` f3cac500…c3c8. The status line of the
first run records peak RSS 0. That number is wrong: the RSS poll of `run_sat.py` read only the
processes of the terminal (`ps` without `-ax`), so the 8 GiB cap was not enforced in that run.
Fixed before the second run, whose peak was 111 MB.

**The cut contains the whole certificate.** Checked against the tag file (0 of 84 missing):

- the 60 rows |Φ(v)| = 2 (PT at the point 0);
- the 12 Step A rows (LM on the cross pairs of P_T, among the 15 LM rows on {0, x}, x ∈ P_T);
- the 12 Step B rows (PT at 2s for {0, x});
- the G1 and G3 rows at {0, 1}, {0, 2} and {0, 3} (Step 4) and the K units.

So `neg_deg3_T` is unsatisfiable by Theorem P′ (PROVED (choice-free), `Z2Q0Deg3.noKDeg3`), and
Kissat did not refute it in 20 min.

**Reading.** The certificate of Theorem P′ is a parity count: every orbit term f(o) is even
(Step 7) and the rows sum to 63. Mod 2 it is linear only in the per-orbit options
(Φ(v), Φ(tv)), which are monomials of degree 4 in X. `gf2_rows.py` on the same 294 rows, with
the products X·X as free variables: 231 equations (the G1 rows and K units become fixed values),
rank 193, consistent mod 2. Resolution has no short proofs of parity sums of this kind in
general, and Kissat 4.0.4 has no Gaussian elimination (its XOR gates serve only congruence
closure).

**Consequence.** The negative control of prompt 31 §2 fails. By the rule of §2, no k = 14 UNSAT
verdict from this pipeline counts, and an UNKNOWN on a lead-A system says nothing. A SAT verdict
is still a checked statement about the encoded system: the model is evaluated clause by clause
and decoded by `model_check.py`.

## 3. Lead A: K-degree 1 at the anchor, with its K-neighbour (EXPLORED, no verdict)

Anchor e = 0 with K-neighbour f = 1. By P′ and BL2 the pattern at 0 is (5,1) (note 36 §3.1),
and its 5-block is T = {2, …, 6}. The K-degree of 1 gives two subcases:

- (i) deg_K(1) = 1: K unit 0-1 and the binaries !0-s, !1-s for s = 2..6. The pattern at 1 is
  also (5,1), with the same T.
- (ii) deg_K(1) = 2 with K-neighbour 2: the unit 1-2 replaces !1-2. The pattern at 1 is (4,1,1).

By P′ these are all the cases, up to relabelling the edges 2..6.

| CNF | content | variables / clauses | Kissat 4.0.4 | wall | peak RSS | DRAT |
|---|---|---|---|---|---|---|
| `A3i` | PT, LM:0, LM:1, LMX:0:1, G:0:1, BLK:0, BLK:1; subcase (i) | 104,362 / 478,897 | `s UNKNOWN` | 1200.2 s | 124 MB | deleted |
| `O1` | one-anchor cut of `A3i`, 428 rows: PT at the point 0, PT on the 24 far vertices over E_0, LM inside those 24, G1 and G3 at {0,1}, BLK:0, the K rows at 0 | 104,362 / 147,147 | `s UNKNOWN` | 1201.1 s | 115 MB | deleted |

sha256: `A3i.cnf` 1c775ad3…e592, `O1.cnf` 0e04a698…fade0. The DRAT of `O1` had reached
4.3 GB after 17 min. A disk guard was set to stop the run below 2 GiB free; it did not fire.
Built and not run:

- `A0i` (PT, LM:0, LM:1, G:0:1; 57,762 / 309,037);
- `A1i` (`A0i` + LMX:0:1; 104,362 / 478,877);
- `A2i` (`A0i` + BLK:0, BLK:1; 57,762 / 309,057);
- `A3ii` (subcase (ii) of `A3i`; 478,898 clauses);
- the row cuts `A4i`, `A4ii` of `A3i`, `A3ii` (943 rows, 446,577 and 446,578 clauses).

The variable counts include the AND variables of the parent system that a cut does not use.

**Reading.** The negative control failed (§2.2), so neither UNKNOWN says anything about
satisfiability. No run produced a model. Lead B starts from a satisfiable local system, so it has
nothing to work from.

## 4. Hand work in parallel (toward lead C): a transversal count on Γ_T

Notation as in note 23 §1–2:

- p = 2e is the anchor, W the 60 far vertices avoiding E_e, Φ = Φ_p and Ψ(w) = tΦ(tw).
- C is the W × N(L_e) incidence matrix.
- T is a union of blocks at e, b = |T|, and P_T its 2b points.
- Γ_T is the union of the components Γ_B, B ⊂ T, of the cubic graph A_N(L_e) (6b vertices).

None of this is formalized.

### 4.1 Transversal count (k-general)

For a transversal D of the b twin pairs of P_T, put S_D = D ∪ {{p, y} : y ∈ P_T}. It contains
one vertex of each t-orbit of Γ_T. With n_w = |N(w) ∩ S_D| = |w ∩ D| + |Φ(w) ∩ P_T|,

  Σ_{w ∈ W} n_w² = 1ᵀ CᵀC 1 (over S_D) = 3(k − 2)b + 13b² − 19b.

*Proof.* Apply CTC (note 23 §1.2) to the indicator of S_D:

- 1ᵀ1 = 3b and 1ᵀJ1 = 9b².
- A_N has 2b edges inside S_D: b star edges {p, y} – {p, μ_p y}, and the b edges
  x – {p, x}, x ∈ D.
- The degrees into S_D are 1 at x ∈ D, 2 at x ∈ P_T − D, and 1 + [y ∈ D] at {p, y} and at
  {p′, y}. So ‖A_N 1‖² = 15b.
- The three groups meet S_D in b, 2b and 0 vertices, so the group term is 5b².

Total: 3b(k − 2) + 18b² − 4b − 15b − 5b². ∎

Screen (`screen_gram.py`): all 363 control involutions, every anchor, every block and the union of
all blocks, at most 64 transversals each. 0 failures in 360,000 transversals. The same run checks
G({p, y}, {p′, y′}) = 2 − 2[μ_p y = β y] (0 failures). `screen_iota.py` checks the star-to-star
entries of CᵀC (the N-identity), also with 0 failures.

### 4.2 Mod 4 at k = 14: a second proof of `noBlockUnion3`

Summing the block law over T gives n_w + n_{tw} = |w ∩ P_T| + |Φ(w) ∩ P_T| + |Ψ(w) ∩ P_T| = b,
because |tw ∩ D| = |w ∩ P_T| − |w ∩ D|.

- For b odd, one of n_w, n_{tw} is even. So n_w² + n_{tw}² = b² − 2 n_w n_{tw} ≡ 1 (mod 4),
  and the sum over the 30 t-orbits of W is ≡ 2 (mod 4).
- At k = 14 the right side of §4.1 is 13b² + 17b ≡ b(b + 1) (mod 4).

So b ≡ 3 (mod 4) is impossible. At m = 7 this is the statement of `noBlockUnion3`, which is
already PROVED (choice-free) (note 24). The count is silent at b = 1 and b = 5, so the even-block
law is not a mod-4 consequence of it.

### 4.3 What the count says at b = 5

At a (5,1) anchor e with K-neighbour f (q = 2f), T is the five other edges and P_T = Y − E_f.

- For S_D, n_w ≤ 4, since each term is at most 2. So every t-orbit of W has
  {n_w, n_{tw}} = {1, 4} or {2, 3}, contributing 17 or 13.
- With 30 orbits, 390 + 4c = 410 gives c = 5 orbits of the first kind, for every D.

Hence, for each of the 32 transversals D,

  #{w ∈ W : w ⊂ D, Φ(w) ⊂ P_T} = 5.   (*)

Let W_{ef} be the 40 far vertices whose base lies in P_T, and P = {w ∈ W_{ef} : Φ(w) ⊂ P_T}.

- Summing (*) over D gives |P| = 20.
- The block law forbids w and tw both in P (2 + 2 + 2 > 5). So P has exactly one vertex in each
  of the 20 t-orbits of W_{ef}.
- For a pair {i, j} ⊂ T, the two choices of P share one point, at i or at j. Read that as an arc
  of K₅ (vertex set T) pointing to the shared end.
- Then (*) says: every vertex of K₅ has even in-degree, and its arcs split evenly between its
  two points.

`screen_pointing.py` (all 2²⁰ choices) finds 2,688 such P, with in-degree types (4,2,2,2,0) 1,920
times and (2,2,2,2,2) 768 times.

**(*) is not new.** It is equivalent to P being 4-regular as a graph on P_T. Let in_i^s be the
number of arcs whose shared point is the point s of edge i, and d_i = in_i^0 + in_i^1. Then that
point has degree 2·in_i^s + 4 − d_i in P, so 4-regularity is exactly in_i^0 = in_i^1. And
4-regularity already follows from S1 and the PT rows:

- By S1, each w ∈ W_{ef} sees exactly one cell of the grid of {e, f}: {p,q}, {p,q′}, {p′,q} or
  {p′,q′}. Φ(w) ⊂ P_T iff that cell lies in row p′. So P = V_{p′q} ∪ V_{p′q′}, where V_c is the
  set of w ∈ W_{ef} that see the cell c.
- The PT row at a point x ∈ P_T and the cell c gives #{w ∈ star(x) : w ~ c} = 2. Kind 2 at {e, f}
  puts both of these w in W_{ef}.
- So each V_c is a 2-factor on P_T (10 bases), and P is 4-regular.

### 4.4 The second anchor in subcase (i)

In (i), f also has pattern (5,1) with the same T. So (*) holds at f for
F = {w ∈ W_{ef} : Φ_q(w) ⊂ P_T} = V_{pq′} ∪ V_{p′q′}, with V_{pq} = tV_{p′q′} and
V_{pq′} = tV_{p′q}.

`screen_two_anchor.py` checks all 289,536 splits of the 2,688 balanced P into two 2-factors:
every split gives a balanced F. The reason is that a 2-factor V on P_T satisfies
|V ∩ E(D)| = |V ∩ E(tD)|. Put σ(x) = +1 for x ∈ D and −1 otherwise. An edge {x, y} contributes
(σ(x) + σ(y))/2 to the difference. Every point has degree 2 in V, so the difference is
Σ_x σ(x) = 0. So the count at the second anchor follows from the count at the first, and there is
no contradiction.

### 4.5 Reading

The transversal count is a sum of squares of CᵀC. It is therefore implied by the λ/μ rows (LM,
PT) and by S1, which the systems of §3 contain. Mod 4 it excludes unions of size 3 and nothing
at size 5. Lead C proper, a fixed-point-free involution on the non-K edge-pairs through e, is
not done: I found no candidate pairing.

## 5. Checkpoint after lead A (interim, 2026-10-30)

Lead A produced no verdict.

- Kissat 4.0.4 returned `s UNKNOWN` after 20 min on the full two-anchor system of subcase (i)
  (`A3i`, 104,362 variables, 478,897 clauses).
- On its one-anchor cut (`O1`, 147,147 clauses) it also returned `s UNKNOWN` after 20 min.
- Subcase (ii) was not run.

The negative control failed (§2.2): Kissat cannot refute the 294-row cut that provably contains
the certificate of Theorem P′. So these UNKNOWNs carry no information, and no UNSAT from this
pipeline would count. No SAT model appeared either, so lead B has nothing to start from.

The hand work in parallel (§4):

- It gives a k-general transversal count on Γ_T, screened with 0 failures on 360,000 control
  transversals.
- Mod 4, that count reproves `noBlockUnion3`.
- At b = 5 it reduces to the 4-regularity of P = V_{p′q} ∪ V_{p′q′}, which S1 and the PT rows
  already give. The second anchor of subcase (i) adds nothing.

The even-block law stays **PENDING**, hZ2 stays **PENDING**, and none of r00–r07 is removed.

If there is an obstruction, it needs one of two things. The first is an input that is not a sum
of squares of CᵀC, such as the A_W adjacency between W_{ef} vertices or exact-cover rows at a
third anchor. The second is a refutation of the parity kind that the P′ certificate is, which
Kissat did not find on the control.

## 6. Four-state table (final, covering §1–§10)

| item | state | evidence |
|---|---|---|
| hZ2 | PENDING | r00–r07 unrefuted; none removed here |
| Even-block law (pattern (5,1) at K-degree 1) | PENDING | §3–§10 |
| `Z2Twist.fv_ne_tw`, `Z2Twist.no_twist`, `Z2Twist.lemma2B_of_no_twist` | PROVED (choice-free), axioms [propext, Quot.sound] | §7.5 |
| Kissat encoder, positive controls | EXPLORED: 0 violated clauses on every control tested; Paley(9) m = 2 `s SATISFIABLE` | §2.1 |
| Kissat encoder, negative control (P′ at K-degree 3) | failed: `s UNKNOWN` twice in 20 min, although the cut contains the P′ certificate; pipeline dropped (amendment §0) | §2.2, §7.0 |
| Lead A, `A3i` and `O1` (Kissat) | EXPLORED: `s UNKNOWN`, 1200.2 s and 1201.1 s; no information (failed control) | §3 |
| Transversal count (§4.1) | hand proof (k-general), not formalized; screen EXPLORED, 0 failures | §4.1 |
| Mod-4 reproof of `noBlockUnion3` (§4.2) | hand proof, not formalized; the statement is `Z2BlockUnion.noBlockUnion3`, PROVED (choice-free) | §4.2 |
| (*) and the pointing structure at b = 5; second anchor in subcase (i) (§4.3, §4.4) | hand proofs; screens EXPLORED; no contradiction | §4.3, §4.4 |
| Option-system negative control (P′, 11 classes) | EXPLORED: GF(2) inconsistent 11/11, 51-row certificate of P′. The theorem itself is `Z2Q0Deg3.noKDeg3`, recorded as PROVED (choice-free) in its docstring and not rebuilt here | §7.2 |
| Option-system positive controls | EXPLORED: Γ₃ plug-in 0 of 1,072 rows violated; Paley(9) m = 2 vacuous | §7.2 |
| Solver control (Γ₃ restricted, 4,590 options) | EXPLORED: MILP time limit at 1,800 s with no primal solution | §7.2 |
| One anchor, 318 classes, GF(2) and LP | EXPLORED: GF(2) consistent 318/318; LP infeasible 19 (twisted), feasible 299 | §7.4 |
| Two anchors, 598 systems, GF(2) and LP | EXPLORED: GF(2) consistent and LP feasible in all 598 (one random star at f per class and subcase) | §7.6 |
| One-point MILP, 7 systems | EXPLORED: time limit at 1,800 s in all 7; no integer point, no infeasibility proof | §7.7 |
| A_W stage (§1.3) | not run: no integer-feasible one-point solution | §7.7 |
| CryptoMiniSat with Gauss-Jordan (amendment §2) | not run; dropped | §8 |
| Partner facts at an anchor (§9.1) | hand proof (k-general), not formalized | §9.1 |
| Lead C screens (pairings, words, Fix) | EXPLORED: neither edge map ι_μ, ι_ν̃ nor any of the 93 palindromic words of length ≤ 9 pairs the non-K edges at all 1,080 control anchors with a non-K edge; no A/B controls | §9.2 |
| Lead C | PENDING: no pairing, no proof | §9 |
| Lead D (odd-cycle analogue for C₃) | PENDING: no proof; C₃ with Z = ∅ consistent at the orientation level | §10 |
| New Lean modules | `Conway/Z2Twist.lean` (§7.5) | §7.5 |

## 7. Prompt 31b: the integer step of note 22

### 7.0 Housekeeping (§0 of the amendment)

- The background shell `bm3crljxk`, an ssh poll of omarchy, was stopped. An ssh control-master
  process (PID 40792) that I had not started was left alone; it has since exited. At 12:52 CET no
  ssh process was running (`pgrep`). Nothing in §7–§10 used ssh or omarchy.
- The Kissat pipeline of §1–§3 is dropped for k = 14 verdicts. Its encoder, controls and runs
  stay in this note as a record.

Tools: Python 3 with scipy 1.18.1 (HiGHS through `scipy.optimize.linprog` and
`scipy.optimize.milp`), at `nice -n 10` under `caffeinate -i`, one run at a time, at most 8 GiB.
Files in `~/conway_scratch/even_block_20261030/intstep/`.

### 7.1 Formulation (`optsys.py`, `intstep.py`, EXPLORED tools)

`optsys.py` rewrites the one-point rows of `scripts/z2_q0_global/global_anchor.py` (note 22) for
2m points, so the same code runs at m = 7 and on the m = 11 controls. `global_anchor.py` is
unchanged. At an anchor e (point u = 2e, star (μ, ν̃) on the 2m − 2 points off E_e), each t-orbit
{v, tv} of W gets one 0/1 variable per option (A, B) = (Φ_u(v), Φ_u(tv)). Here A and B are
2-subsets of the points off E_e that are not μ-pairs. The rows are exact over Z:

- orbit: one option per orbit;
- A(S): each non-μ pair S is Φ_u of exactly one w ∈ W (Step A);
- B(a, x): #{w : a ∈ w, x ∈ Φ_u(w)} = 2 − [μx = a] − [ν̃x = a′] (Step B), with its two diagonal
  forms Bov(a) and Btw(a);
- C4(x, w): the number of common W-neighbours of {u, x} and {u′, w}, with the right-hand side
  read off the star;
- G1 (an option filter) and G3, at each kind-2 edge s of e: an orbit meeting E_s sees no cell,
  every other orbit sees at most one, and the number of orbits avoiding E_s that see one is
  N_s − (k − 4)(k − 14)/4. At k = 14 that is N_s (S1).
- links between two anchors: the four bits {u₁,u₂} ~ v, {u₁,u₂} ~ tv, {u₁,u₂′} ~ v and
  {u₁′,u₂} ~ v, read at both anchors (note 22 §4).

There are no pins: the stars at the points of v are not fixed, so each orbit carries every
option that G1 and G3 allow. The capacity-parity rows of `global_anchor.py` are not used.

At m = 7, K = {01} and the single anchor e = 0 there are 30 orbits, 48,000 option variables and
379 rows (orbit 30, A 60, B 120, Bov 12, Btw 12, C4 144, G3 1).

`intstep.py` runs the stages in order:

1. GF(2) elimination;
2. the LP relaxation, with a minimum-‖y‖₁ Farkas certificate when it is infeasible;
3. the 0-1 MILP;
4. on a MILP solution, the A_W stage `aw.py` at anchor 0: the C-rows of the 8 W-neighbours of
   each v sum to R(v, ·), and λ/μ for A_W are added by row generation.

`intstep_batch.py` runs the jobs one at a time, each in its own process group at `nice -n 10`.
It kills a job at the MILP limit plus 1,500 s or above 8 GiB.

### 7.2 Controls, run first (§1.4)

**Negative control (P′).** K = {01, 02, 03} at anchor 0, with free edges 4..6. Every admissible
star was taken up to the stabilizer: 11 classes, 200 stars, connectivity not required
(`star_classes.py 3 0`). Each system has 10,368 options and 381 rows.

- GF(2) is inconsistent in all 11 systems, with rank 121.
- The certificate is the same in each: 51 rows (orbit 27, A 12, B 12), every option coefficient
  even, right-hand side 63. That is the certificate of Theorem P′.
- Wall time was 0.1 s per system.

Passed.

**Positive controls.** `intstep_controls.py` builds the same rows from a control's own star. It
takes the control's K-edges at the anchor as kind-2 edges (G1 and the k-general G3), and pins
from the control's stars at the other points. Pins only remove options, so a point of the pinned
system is a point of the pin-free one.

| control | anchor | system | plug-in |
|---|---|---|---|
| Γ₃ inv 0, m = 11 (k = 22) | e = 2, K-edges 1, 3 at e, block type Z⁸ | 90 orbits, 798,488 options, 1,072 rows | the control's option is in every orbit's list; its point violates 0 of 1,072 rows |
| Paley(9), m = 2, K-degree 1 | e = 0 | W = ∅: no variables; 9 rows, all with right-hand side 0 | vacuous, hence feasible |

So the encoder does not over-constrain: passed. At m = 2 the Paley(9) control is vacuous.

**Solver control (an addition of mine).** I restricted the Γ₃ system to the control's own
option plus 50 random options per orbit (4,590 options, 1,072 rows).

- GF(2) was consistent (rank 759) and the LP feasible (2.9 s).
- **The MILP reached its 1,800 s time limit with no primal solution.**
- The A_W stage on the control's own options is feasible, and λ/μ hold (0.6 s).

So HiGHS did not find, in 30 min, a known feasible point of a system with a tenth of the k = 14
variables (though with 1,072 rows against 379). A MILP time limit at k = 14 therefore says
nothing; only an infeasibility proof would.

### 7.3 Stars up to symmetry (§1.1)

At e = 0 with K = {01}:

- the K-edge 1 is twin under μ and ν̃;
- the other five edges T = {2, …, 6} form one block, pattern (5,1) (note 36 §3.1).

A star is then a pair (μ, ν̃) of perfect matchings on the 10 points of T with two properties: no
edge is twin under both, and ⟨μ, ν̃, τ⟩ is transitive on the edges of T. There are 824,064 such
stars.

The stabilizer of K and of the anchor edge E_0 acts on these stars through the hyperoctahedral
group B₅ of T, of order 3,840: it permutes the five edges and swaps the two points inside each.

- The swap inside E_1 fixes every star.
- The swap p ↔ p′ inside E_0 acts as conjugation by τ restricted to T, which lies in B₅.

`star_classes.py 5 1` finds 318 classes. Their orbit sizes sum to 824,064, and they fall into 15
block types.

### 7.4 One anchor, every class: GF(2) and LP (`jobs_lp1.txt`)

All 318 classes ran with TLIM = 0 (GF(2) and LP only). Every job returned rc 0, at most 4.2 s
and 431 MB per job, 1,302 s in total.

- GF(2) is consistent in all 318 systems (48,000 variables, 379 rows, rank 245).
- The LP is infeasible for 19 classes and feasible for 299.
  - Each of the 19 Farkas certificates is a single row: the C4 row (x, x) with right-hand side
    −1.
  - These 19 classes are exactly the classes with a twisted edge (§7.5), 46,080 stars: 10 of
    type Z⁵, 3 each of AZ⁴ and BZ⁴, and one each of A²Z³, ABZ³ and B²Z³.
  - The other 299 classes (777,984 stars) are LP-feasible.

| type | classes | | type | classes | | type | classes |
|---|---|---|---|---|---|---|---|
| A⁵ | 1 | | A²BZ² | 6 | | B³Z² | 5 |
| A³BZ | 1 | | A²Z³ | 16 | | B²Z³ | 16 |
| A³Z² | 5 | | AB³Z | 1 | | BZ⁴ | 57 |
| A²B²Z | 1 | | AB²Z² | 6 | | Z⁵ | 104 |
| AZ⁴ | 57 | | ABZ³ | 22 | | B⁵ | 1 |

(Untwisted classes per block type, 299 in all.) A⁵ (μ = τ on T, class 0) and B⁵ (ν̃ = τ on T,
class 181) are the source and the sink of P0, the only types possible when z_e = 0.

### 7.5 The twisted-edge lemma (k-general; `Conway/Z2Twist.lean`)

**Lemma.** At an anchor point p, for every x off E_p, the relations ν̃_p(x) = μ_p(x′) and
ν̃_p(x′) = μ_p(x) do not both hold.

*Proof.* Put y = μ_p(x) and z = μ_p(x′), so that ν̃_p(x) = z and ν̃_p(x′) = y. The far vertices
P = {p, x} and Q = {p′, x} are distinct and both contain x. Then:

- U = {p, y} is adjacent to P, since μ_p(x) = y, and to Q, by the flip image of ν̃_p(x′) = y;
- W = {p′, z′} is adjacent to P, since ν̃_p(x) = z, and to Q, by the flip image of μ_p(x′) = z;
- U ≠ W, because U contains p and W does not.

So P and Q have three common neighbours, x, U and W. That is impossible when λ = 1 and μ = 2. ∎

Read in Γ_e, the lemma says that in a 4-cycle alternating μ and ν̃, the points x and x′ are never
opposite vertices.

- `Z2TwoBlock.lemma2B` is the case z = y′, where μ_p maps the edge of x onto an edge.
- The Lean proof is the proof of `lemma2B` with W = {p′, z′} in place of {p′, μ_p(x)}, through
  `twoB_core`.

In the option system the lemma is the C4 row (x, x). Its right-hand side is
1 − [μx = ν̃x′] − [ν̃x = μx′], which equals −1 exactly at a twisted edge. No other row has a
negative right-hand side. Note 22 §6.2 already found this row as a defect of random star draws.
What is new here is that it holds for every flip-invariant Conway residual, with a Lean proof.

| theorem | statement | axioms |
|---|---|---|
| `Z2Twist.fv_ne_tw` | a far vertex through p is not a far vertex through p′ (`decide +kernel`) | [propext, Quot.sound] |
| `Z2Twist.no_twist` | the lemma | [propext, Quot.sound] |
| `Z2Twist.lemma2B_of_no_twist` | `lemma2B` as the case z = y′ | [propext, Quot.sound] |

All three are **PROVED (choice-free)**. The axiom sets were printed by two commands, both run
under `scratch/lead_bounded_long_20261011.py` with limits of 1,200 s and 4 GiB, both rc 0:

- `lake build Conway.Z2Twist` (43 jobs). It compiled the final file in 3.5 s at 12:49 and
  replayed it at 17:31. Logs: `scratch/even_block_20261030/z2twist_build2.log` and
  `z2twist_build3.log`.
- `lake env lean Conway/Z2Twist.lean`, rerun on the final file at 17:31 (4.1 s). Log:
  `z2twist_env3.log`.

The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `grind`, `by_cases`, `split` or
`omega`. `import Conway.Z2Twist` is the last line of `Conway.lean`.

The lemma removes 19 of the 318 classes. It excludes no block pattern on its own.

### 7.6 Two anchors: GF(2) and LP (`jobs_lp2.txt`)

The second anchor is f = 1, the K-neighbour of e. `star2_sample.py` draws its star in two
subcases (note 36 §3):

- (i) f also has pattern (5,1), with K-edge 0 and the same T = {2, …, 6};
- (ii) f has pattern (4,1,1): a second K-edge g, drawn uniformly from T, and one 4-block on
  T − {g}.

Each star is drawn uniformly by rejection among admissible pairs. Admissible means no edge twin
under both maps, a connected edge graph, and no twisted edge (§7.5). The seeds are 31001 for (i)
and 31002 for (ii). The j-th untwisted class at e = 0 is paired with the j-th star of each
subcase, which gives 598 systems. The 80 link rows tie the two anchors (§7.1).

All 598 jobs ran with TLIM = 0 (GF(2) and LP only). Each returned rc 0, using at most 18.5 s
and 615 MB, 4,166 s in total.

| subcase | systems | variables (e + f) | rows | GF(2) | LP |
|---|---|---|---|---|---|
| (i) | 299 | 96,000 (48,000 + 48,000) | 838 | consistent, rank 536 in all | feasible in all |
| (ii) | 299 | 69,888 (48,000 + 21,888) | 839 | consistent, rank 517 in all | feasible in all |

The largest LP time was 10.0 s and the mean 3.5 s. GF(2) and the LP refute none of these
systems.

A random star at f is one sample out of a large set, so these runs test pairs, not classes. An
LP-feasible pair says nothing about the other stars at f. An LP-infeasible pair would have
refuted only that pair.

### 7.7 One-point MILP, 30 min each (§1.2, §1.3)

The amendment asks for a reasoned sample if there are more than about 200 classes. There are
318, so I took seven systems:

- class 0 (A⁵) and class 181 (B⁵): the source and the sink of P0, the only types possible when
  z_e = 0;
- class 245: the only class with μ = ν̃ on T (f_e = 5, Fix = all points off E_e);
- classes 153 and 141: the lowest-numbered untwisted Z⁵ classes with trivial stabilizer
  (orbit 3,840), with f_e = 0 and f_e = 1. Z⁵ is the most numerous type (104 classes), and
  f_e = 1 is a case where Fix is not τ-closed (§9.3);
- class 0 with the first second-anchor star of each subcase (`si_000`, `sii_000`): the two
  two-anchor systems.

Each ran under `intstep_batch.py` (`jobs_milp.txt`): TLIM = 1,800 s, `nice -n 10`,
`caffeinate -i`, one job at a time, killed at 3,300 s or 8 GiB. The HiGHS log is in `NAME.log`
(`MILP_DISP=1`).

All seven ran between 14:00 and 17:31. Each returned rc 0, none was killed, and each took
1,804–1,809 s of wall time and 399–832 MB peak resident memory. HiGHS reported "Time limit
reached" in every run, with primal bound inf and dual bound 0. That means no integer point was
found and no infeasibility was proved.

| job | system | variables / rows | after presolve | nodes | LP iterations |
|---|---|---|---|---|---|
| `m_c000` | class 0 (A⁵) | 48,000 / 379 | 26,000 / 295 | 2,164 | 2,027,044 |
| `m_c181` | class 181 (B⁵) | 48,000 / 379 | 17,700 / 290 | 2,582 | 2,566,440 |
| `m_c245` | class 245 (Z⁵, f_e = 5) | 48,000 / 379 | 35,600 / 295 | 1,217 | 1,551,773 |
| `m_c153` | class 153 (Z⁵, f_e = 0) | 48,000 / 379 | 33,756 / 299 | 1,587 | 1,639,089 |
| `m_c141` | class 141 (Z⁵, f_e = 1) | 48,000 / 379 | 40,248 / 301 | 768 | 1,469,223 |
| `m_pi_000` | class 0 with `si_000` (type AZ⁴ at f) | 96,000 / 838 | 59,460 / 674 | 14 | 924,561 |
| `m_pii_000` | class 0 with `sii_000` (type Z⁴ at f) | 69,888 / 839 | 39,904 / 665 | 0 | 1,370,674 |

- Presolve fixes 16–63 % of the option variables to 0, but it decides nothing.
- At one anchor the root node took 114–204 s. After 30 min HiGHS's estimate of the explored
  tree weight was 1.3–3.8 %.
- At two anchors the root node took 1,770 s (`m_pi_000`) or did not finish (`m_pii_000`, 0
  nodes).
- These percentages are HiGHS's tree-weight estimates, not predictions of the run time.
- No run produced an integer point, so the A_W stage of §1.3 (`aw.py`) had nothing to run on.

### 7.8 Reading (§1.5)

§1.5 of the amendment lists three outcomes. This is the third: **only time limits.** By §1.5
the experiment stops here, with the sizes and times of §7.7 as its record.

- The reading "infeasible for every class" does not apply. The LP is infeasible only on the 19
  twisted classes. Their certificate is one C4 row, now the Lean lemma of §7.5.
- The reading "feasible: describe a local solution" does not apply either. No integer point was
  found, at one anchor or at two.
- The solver control of §7.2 shows that HiGHS misses, in 30 min, a point known to exist in a
  smaller system. So the seven time limits say nothing about pattern (5,1).

What the integer step established:

1. the twisted-edge lemma (§7.5);
2. for the other 299 classes, the one-point rows of note 22 are consistent over GF(2) and over
   the reals, at one anchor and on 598 random two-anchor pairs.

So a refutation of (5,1) through these rows would need integer reasoning beyond parity and LP
duality. Examples are a congruence mod 4 (the law at e is the mod-4 statement N_W ≡ 2f_e of
§9.1) or cutting planes. Otherwise it needs rows these systems do not have, such as a third
anchor or the A_W rows.

Neither was tried. Each would be a new lead, and by §4 of the amendment a new lead needs
Antonio's approval.

## 8. §2 of the amendment (CryptoMiniSat with Gauss-Jordan): not run

I did not install CryptoMiniSat. For the test to succeed, Gauss-Jordan elimination combined with
CDCL would have to find the P′ certificate in `neg_deg3_T`.

- §2.2 already settled the linear part: the 294 rows read mod 2, with the products X·X as free
  variables, are consistent (231 equations, rank 193). So the XOR clauses alone are satisfiable.
- The certificate is linear only in the per-orbit options. Those are degree-4 monomials in X,
  which the CNF reaches only through its AND gates. CDCL would have to rebuild them, and Kissat
  did not in 20 min.

I judged the chance of a refutation too small to install a solver for. That is a judgment, not a
measurement; the amendment made the test optional. The local SAT route stays dropped.

## 9. Lead C: a pairing of the non-K edges at e (by hand and on the controls)

The law at e says that the m − 1 − κ_e non-K edges at e come in pairs. At a (5,1) anchor there
are five of them. So any such pairing, proved k-generally, refutes the pattern.

### 9.1 Partner facts at an anchor (k-general, by hand, not formalized)

Let O_x be the t-orbit of {p, x} for x off E_e (2(m − 1) orbits through e), and
Fix = Fix(μ_p ν̃_p) = {x : μ_p x = ν̃_p x}. The common neighbours of {p, x} and {p′, x′} form one
t-orbit, the partner of O_x (`Z2Partner.partner`). Reading them off the star gives:

1. For x ∈ Fix the partner of O_x is O_y, with y = μ_p x.
   - On a K-edge this is the mate (kind 2).
   - Otherwise y lies on another edge, and both edges have label Z.
2. For x ∉ Fix the partner of O_x is a W-orbit {w, tw} with Φ(w) ∩ Φ(tw) = {x}.
3. The partner map is injective, so:
   - |Φ(w) ∩ Φ(tw)| ≤ 1 for every w ∈ W;
   - N_W := #{W-orbits with Φ(w) ∩ Φ(tw) ≠ ∅} = 2(m − 1) − |Fix|.

   The C4 rows (x, x′), which count #{v ∈ W : x ∈ Φ(v) ∩ Φ(tv)} = 2 − 2[x ∈ Fix], are the row
   form of 2 and 3.
4. Fix is closed under μ_p, which agrees with ν̃_p on Fix.
   - Write |Fix| = 2κ_e + 2f_e, where f_e is the number of non-twin pairs common to μ_p and ν̃_p.
   - Then the law at e is equivalent to N_W ≡ 2f_e (mod 4).
5. If Fix is τ-closed, it is ⟨μ_p, ν̃_p, τ⟩-invariant, so it is a union of blocks. Then on each
   block either μ_p = ν̃_p or Fix is empty.

At a (5,1) anchor of k = 14, N_W = 10 − 2f_e. So exactly one of "f_e is even" and
"N_W ≡ 0 (mod 4)" fails there.

### 9.2 Screens on the controls (`screen_pairing.py`, `screen_words.py`, EXPLORED)

`screen_pairing.py` covers all 363 control involutions at every anchor, 3,912 anchors in all
(`screen_pairing.log`, rc 0, 1.9 s):

| graph | anchors | labels | blocks | f_e | μ commutes with τ | ν̃ commutes with τ |
|---|---|---|---|---|---|---|
| Paley(9) | 18 | K | (1) | 0 | all | all |
| BvLS | 2,673 | K¹⁰ | (1¹⁰) | 0 | all | all |
| Γ′ | 33 | K¹⁰ | (1¹⁰) | 0 | all | all |
| Γ₃ | 297 | K¹⁰: 27, K⁴Z⁶: 216, K²Z⁸: 54 | (1¹⁰), (1⁴,6), (1²,4,4) | 0: 243, 8: 54 | 27 (the all-K anchors) | 27 |
| Γ₄ | 891 | K¹⁰: 81, K⁶Z⁴: 486, K⁴Z⁶: 324 | (1¹⁰), (1⁶,4), (1⁴,6) | 0: 405, 4: 486 | 81 | 405 |

At all 3,912 anchors three things hold:

- Fix is τ-closed;
- N_W = 2(m − 1) − |Fix|;
- N_W ≡ 0 (mod 4).

By item 5, Fix is then empty or everything on each block. The anchors with f_e = 8 (Γ₃) and
f_e = 4 (Γ₄) are those where μ_p = ν̃_p on the whole non-K part.

- The edge maps ι_μ and ι_ν̃ are defined only when the map commutes with τ.
  - ι_μ exists only at all-K anchors.
  - ι_ν̃ also exists at the 324 Γ₄ anchors of type (1⁴,6), and there its fixed edges are exactly
    K_e.
  - Neither exists at the other 756 anchors with a non-K edge.
- `screen_words.py` (`screen_words.log`, rc 0, 3.5 s) tries all 93 palindromic words of odd
  length ≤ 9 in μ_p, ν̃_p and τ, with no letter twice in a row. Each such word is an involution
  of the points off E_e. It pairs the non-K edges if it commutes with τ and its fixed edges are
  exactly K_e.
  - No word does this at all 1,080 control anchors with a non-K edge. The best words cover 540.
  - Some words work at the 540 anchors whose non-K part is one 6-block (216 in Γ₃, 324 in Γ₄),
    for instance ν̃τν̃τν̃ and μτν̃μν̃μν̃τμ.
  - Others work at the 540 anchors with 4-blocks (54 in Γ₃, 486 in Γ₄), for instance μτμ and
    τμτμτ. There μ_p = ν̃_p on the non-K part.
  - No word works on both kinds of anchor.
- No control anchor carries an A or B label. These screens therefore test nothing about A/B
  edges, and the (5,1) types other than Z⁵ have no control at all.

### 9.3 The (5,1) stars (`star_twist.py`)

Over the 299 untwisted classes of §7.3 (all LP-feasible at one anchor):

| f_e | classes | stars | N_W = 10 − 2f_e | Fix τ-closed |
|---|---|---|---|---|
| 0 | 185 | 478,080 | 10 ≡ 2 (mod 4) | yes |
| 1 | 84 | 232,320 | 8 | no |
| 2 | 24 | 57,600 | 6 ≡ 2 | no |
| 3 | 5 | 9,600 | 4 | no |
| 5 | 1 (class 245, μ_p = ν̃_p on T) | 384 | 0 | yes |

- "f_e is even" fails on 90 classes and "N_W ≡ 0 (mod 4)" on 209. Both are statements about the
  star alone, and the one-anchor LP admits every one of these classes.
- τ-closure of Fix holds at every control anchor. On (5,1) stars it means f_e ∈ {0, 5} (item 5:
  T is one block), and it fails on 113 LP-feasible classes. If it were proved, the open (5,1)
  stars would drop to 186 classes: 185 with Fix ∩ T = ∅ and class 245. That would still leave
  the parity statement of item 4 to prove on them.

**Answer to C: no pairing found, no proof.** Neither edge map ι_μ, ι_ν̃ nor any word of length
≤ 9 in μ_p, ν̃_p and τ pairs the non-K edges at every control anchor that has one. Pairings built
from the partner map or from W were not screened. The structural facts of §9.1 restate the law
(item 4) and do not prove it.

## 10. Lead D: an odd-cycle analogue of `noEvenHandshake` for C₃ (r04), by hand

The even-block law is not settled (§7–§9), so prompt 31 §3 D applies in its "if A–C stall" form.

`noEvenHandshake` is a parity count of out-degrees. With Z = ∅, P0 makes a_e even at every vertex
with κ_e = 0 and makes every vertex with κ_e = 1 a source or a sink. If K has no vertex of
K-degree 1, then Σ a_e = |L| forces |L| even, hence |K| odd. C₃ has |K| = 3, so the count is
silent.

At the orientation level C₃ with Z = ∅ is consistent: phase 1 passes (note 29 §3.4). Explicitly,
take K = {01, 02, 12} and let L be the other 18 bases.

- The triangle vertices 0, 1, 2 have κ = 2 and pattern (4,1,1). Their 4-block {3, 4, 5, 6} is
  pure (G2), and P0 makes each of them a source (a = 4) or a sink (a = 0).
- The vertices s = 3..6 have κ = 0, so a_s is even. Let σ be the number of triangle sources.
  Then a_s = (3 − σ) + a′_s, where a′_s is the out-degree of s in the K₄ on {3, 4, 5, 6}, so
  a′_s ≡ σ + 1 (mod 2) for all four s.
- That needs score sequence (3, 1, 1, 1) when σ is even and (2, 2, 2, 0) when σ is odd. Both are
  realized by tournaments on four vertices.

Mod 4 the count does say something. Σ_{s=3..6} a_s = 18 − 4σ ≡ 2 (mod 4), so an odd number of
the four vertices s have a_s ≡ 2 (mod 4).

- A law "a_s ≡ 0 (mod 4) when κ_s = z_s = 0" would therefore exclude C₃ with Z = ∅.
- No such law is known: notes 29, 33 and 36 allow pattern (6) with all six bases out (a_s = 6).
- Every control anchor has labels K and Z only, so no screen can test a law about A/B labels.
- Note 19 found the three-anchor triangle system consistent mod 2.

**Answer to D: no proof.** An odd-cycle analogue would need an input that the orientation data
do not contain, for instance a mod-4 law at κ_e = z_e = 0. I found none.

## Files

New, in `scripts/z2_even_block/`:

- `local_cnf.py`, `run_sat.py`, `control_check.py`, `model_check.py`, `gf2_rows.py`, `subsys.py`,
  `core_rows.py`: the Kissat pipeline of §1–§3, dropped for verdicts and kept as a record;
- `screen_iota.py`, `screen_gram.py`, `screen_pointing.py`, `screen_two_anchor.py` (§4);
- `optsys.py` (the option system for any m), `check_optsys.py` (optsys rows against
  `scripts/z2_q0_global/global_anchor.py` at m = 7), `intstep.py` (GF(2), LP, MILP, A_W),
  `intstep_batch.py`, `bounded.py`, `intstep_controls.py`, `aw.py` (§7.1, §7.2);
- `star_classes.py`, `star_twist.py`, `star2_sample.py` (§7.3–§7.6, §9.3);
- `screen_pairing.py`, `screen_words.py` (§9.2).

Lean: `Conway/Z2Twist.lean` (new, §7.5). `import Conway.Z2Twist` is the last line of
`Conway.lean`. That file also carries other sessions' uncommitted import lines, so it is not part
of the commit of this note.

Scratch: `~/conway_scratch/even_block_20261030/`

- the CNFs and tag files of §1–§3, `status.log` (one JSON line per Kissat run),
  `provenance.txt` (script hashes, scipy 1.18.1, numpy 2.5.3), `screen_pairing.log` and
  `screen_words.log`;
- `intstep/`:
  - the class files (`classes_n5c.json`, `classes_n3.json`, `twist_n5c.json`);
  - the job lists (`jobs_k3.txt`, `jobs_lp1.txt`, `jobs_lp2.txt`, `jobs_milp.txt`);
  - the second-anchor stars (`star2/`);
  - one directory per batch (`k3/`, `lp1/`, `lp2/`, `milp/`), each with `status.log` and one
    JSON record and one log per job;
  - `ctl/`, the log of the solver control of §7.2, and `probe/`, a 60 s test run of class 0.
