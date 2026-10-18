# hZ2 verification log (Track F)

Independent audit of the hZ2 baseline and of later team commits. Branch `feat/hz2-verifier`,
baseline `3c9c665`. States follow AGENTS.md: PROVED / COMPILED / EXPLORED / PENDING.
No production file is modified by this track; audit inputs live in `scratch/hz2_verify/`.

## 1. Baseline audit (commit 3c9c665, 2026-10-18)

### 1.1 Kernel axioms

Command (shared serial wrapper, 600 s / 2 GiB):

    python3 ".../scratch/hz2_serial.py" lake env lean -M2048 -j1 scratch/hz2_verify/AuditZ2Baseline.lean
    python3 ".../scratch/hz2_serial.py" lake env lean -M2048 -j1 scratch/hz2_verify/AuditGrand.lean

Both rc 0 (peak RSS 69 MB and 169 MB; audit stems `feat-hz2-verifier_1792313870815219000`,
`feat-hz2-verifier_1792314942511117000`). Outputs: `scratch/hz2_verify/Audit*.out.txt`.

| theorem | file | axioms |
|---|---|---|
| `alpha1_eq_14`, `t_swaps`, `t_comm`, `X_flip_inv`, `involution_block`, `noInvolution_iff_noFlipResidual` | Z2Block.lean | [propext, Quot.sound] |
| `far_check`, `nf_check` | Z2Block.lean | [propext] |
| `X_self_flip`, `partner` | Z2Partner.lean | [propext, Quot.sound] |
| `disj_check` | Z2Partner.lean | [propext] |
| `relabel`, `three_cases`, `noInvolution_iff_three_cases`, `z_check` | Z2Cases.lean | [propext, Quot.sound] |
| `Cnf.spec_counts`, `Cnf.cnfZ2_eval`, `Cnf.cnfZ2_sound`, `noInvolution_of_cnf` | Z2CNF.lean | [propext, Quot.sound] |
| `level2`, `l2_check2/1/0`, `cnfZ2b_sound`, `noInvolution_of_cnf2` | Z2Cases2.lean | [propext, Quot.sound] |
| `subcases_length` | Z2Cases2.lean | none |
| `unsat_of_cubes` | CnfCube.lean | [propext, Quot.sound] |
| `treeA1_wf`, `treeA2_wf` | Z2Cube.lean | [propext] |
| `z2_c2_s2_of_cubes1/2` | Z2Cube.lean | [propext, Quot.sound] |
| `noInvolutionOneFixed_iff_block`, `_iff_three_cases`, `_of_cnf`, `conway_aut_trivial_of_hypotheses`, `InvolutionFixed.conway_involution_fixed` | GrandClassification.lean, InvolutionFixed.lean | [propext, Quot.sound] |

All of these are PROVED (choice-free). No `sorry`, `native_decide`, `axiom`,
`implemented_by` or `ofReduceBool` token occurs outside comments in Z2Block, Z2Partner,
Z2Cases, Z2CNF, Z2Cases2, Z2Cube, CnfCube, GrandClassification, Z2Cnf.lean, Z2Cnf2.lean.

### 1.2 Statements against claims

Checked from the elaborated `#check`/`#print` output, not from docstrings:

- `NoInvolutionOneFixed` is `¬ ∃ A, ConwayAdj A ∧ ∃ t, Bijective t ∧ t^[2] = id ∧
  HasExactlyOneFixedPoint t ∧ ∀ i j, A (t i) (t j) = A i j`; `HasExactlyOneFixedPoint t` is
  `∃ x, t x = x ∧ ∀ i, t i = i → i = x`. `ConwayAdj` is zero diagonal, symmetric, 0/1 and
  A² + A = 12 I + 2 J (Matrix.lean:81, `targetRHS`). This matches srg(99, 14, 1, 2).
- `noInvolution_of_cnf2` has hypothesis "every one of the 23 `cnfZ2b` CNFs in `subcases` is
  unsatisfiable" and conclusion the body of `NoInvolutionOneFixed`. `#eval` of `subcases`
  gives exactly the 23 triples (cn, y1, s) named in proofs/z2_cases/cnf_sha256.txt
  (`Z2_c{t}_s{s}`, s the Fin 84 index): c2: y1 = 44 = {4,6}, s ∈ {0,1,2,6,45,46,72};
  c1: y1 = 1 = {0,3}, s ∈ {0,2,3,4,24,25,26,44,60}; c0: y1 = 1, s ∈ {0,2,6,44,45,46,72}.
- `cases_pairs`: y0 = {0,2}, cn2 = {0,3} (orbit {1,2}, same edge-pair {E0,E1}: type 2),
  cn1 = {0,4} (type 1), cn0 = {4,6} (type 0). Matches docs/hZ2_block_analysis.md §7.
- `PartnerAt X n` is `X cy0 n = 1 ∧ X cy0 (flip84 n) = 1`. With flip invariance this says
  that n and flip84 n are the two common neighbours of y0 and flip84 y0, i.e. the partner
  orbit. `PairAt X u v` is the same for an arbitrary u.
- `GrandClassification` at 3c9c665 exposes only the 3-case route (`Z2CnfUnsat`). The
  23-subcase route `noInvolution_of_cnf2` and the cube bridges are not imported there.
- Z2Cube: `#eval` gives y2a = 3 = {0,5}, y3a = 4 = {0,6}, `treeA1.size` = 38,
  `treeA2.size` = 1298. 38 = 37 free orbit representatives + the all-negative leaf;
  1298 = 1 (r = orbit of y3a) + 36 × 36 + 1. The split variables a(y, k, flip84 y) are
  constrained in the CNF because y < flip84 y makes (y, flip84 y) a `repOK` pair.

### 1.3 What the certificates do and do not give

Three levels must be kept apart:

1. **CNF scope.** A CaDiCaL `s UNSATISFIABLE` with drat-trim `s VERIFIED` certifies that the
   DIMACS file is unsatisfiable. It is tied to the Lean formula only through the exporter
   (`toDimacs`, Z3FpfCNF.lean:903) and the sha256 of the exported file. The kernel never
   sees the DRAT proof.
2. **Graph configuration exclusion.** Through `cnfZ2b_sound` (PROVED), one CNF refutation
   gives `¬ ∃ X, FlipConway X ∧ PartnerAt X cn ∧ PairAt X y1 s`, for that one triple,
   conditional on item 1.
3. **hZ2.** Needs all 23 triples (or an equivalent cover). The six certified triples
   (proofs/z2_cases) do not give hZ2. hZ2 remains PENDING.

DIMACS fidelity note (structural argument, not machine-checked): `toDimacs` writes one clause
per line and ends it with `0`. A literal `0` inside a Lean clause would split the DIMACS
clause into stronger clauses, so DIMACS UNSAT would not imply Lean UNSAT. In `cnfZ2b`
every literal is `xl` (> 0), `al` (≥ 7057), a counter variable `sv` (≥ `baseVars` =
599761) or an in-range `lits.getD` entry, so no literal is 0. The exporter audit belongs
to Track B.

### 1.4 Hand derivations (independent)

Notation: τ = flip84, y ∈ Δ, O = {y, τy}. X is symmetric 0/1, zero diagonal, τ-invariant,
X² + X = K with K(y, y) = 12 and K(y, z) = 2 − |y ∩ z| for y ≠ z (`kEntry`,
Z84Subconstituent.lean:50). Hence K = 10 I + 2 J − S, S the "share a point" 0/1 matrix.
The N–Δ rows (`second_subconstituent_reduction`) say: the number of Δ-neighbours of y
through the point v equals c_y(v) = 2 − [v ∈ y] − [v′ ∈ y].

**Partner existence, uniqueness, reciprocity.** y ≁ τy (`X_self_flip`). By μ = 2 they have
exactly two common neighbours, none in N ∪ {a} (no point lies in both y and τy, and a is not
adjacent to Δ). The set is τ-invariant and τ has no fixed point on Δ, so it is one orbit
O* = {w, τw}. Since y ~ w and y ~ τw, y is a common neighbour of w and τw; so is τy. As
w ≁ τw, μ = 2 gives exactly these two, so O** = O. O* ≠ O because y ≁ y and y ≁ τy.

**The six elementary subcases.** In case t, O(y0)* = O(cn_t), and O(y1) is neither O(y0) nor
O(cn_t) (c2: {4,6} vs {0,2},{0,3}; c1, c0: {0,3} vs {0,2} and {0,4} resp. {4,6}).
If O(y1)* = O(y0), reciprocity gives O(y0)* = O(y1) ≠ O(cn_t): contradiction with
uniqueness. If O(y1)* = O(cn_t), then O(cn_t)* contains both O(y0) and O(y1): four common
neighbours of cn_t and τcn_t, against μ = 2. So s ∈ {0, 1} (c2), {0, 2} (c1), {0, 44} (c0)
are excluded at graph level by partner structure alone, without SAT.
The same argument covers the all-negative leaves of the Z2Cube trees: the partner of y2
(or y3) would lie in an orbit whose partner is already fixed and different.

**Quotient.** Pick a representative y_O per orbit. Define Q[O,O′] = X(y_O, y_O′) + X(y_O, τy_O′)
and Σ[O,O′] = X(y_O, y_O′) − X(y_O, τy_O′). τ-invariance makes Q independent of the
representatives and both matrices symmetric with zero diagonal. On e_O = 1_{y_O} + 1_{τy_O},
X acts by Q; on d_O = 1_{y_O} − 1_{τy_O}, X acts by Σ. Σ ≠ 0 iff Q = 1.
Q = 2 at (O, O′) iff y_O is a common neighbour of y_O′ and τy_O′, i.e. O = O′*: exactly one
2 per row, at the partner.

- Even part of K at O ≠ O′: 2 + 2 − (|y ∩ y′| + |y ∩ τy′|). A point p ∈ E_i of y lies in
  exactly one of y′, τy′ iff i ∈ e(O′), so the bracket is M(O,O′) = |e(O) ∩ e(O′)|. At
  O = O′: K(y,y) + K(y,τy) = 12 + 2 = 14 = 12 + 4 − M(O,O) with M(O,O) = 2.
  So **(U) Q² + Q = 12 I + 4 J − M**, diagonal of M equal to 2.
- Odd part at O ≠ O′: |y ∩ τy′| − |y ∩ y′| = −Σ_{i ∈ e(O)∩e(O′)} g_i(O) g_i(O′); at O = O′:
  12 − 2 = 10 = 12 − G(O,O). So **(S) Σ² + Σ = 12 I − G**, G = Σ_i g_i g_iᵀ, diagonal 2.
  The g_i are pairwise orthogonal with |g_i|² = 12, so G = 12 Π₀.
- N–Δ rows, even part: Σ over both ends of E_i gives **(Ue)** Σ_{O′: i ∈ e(O′)} Q[O,O′] =
  4 − 2[i ∈ e(O)]. Odd part: c_y(i⁰) − c_y(i¹) = 0 gives **(So)** Σ g_i = 0.
- Summing (Ue) over i: 2 · rowsum(Q) = 28 − 4, so rowsum 12. With the diagonal of (U)
  (Σ Q² = 14) and entries in {0,1,2}: one entry 2 and ten entries 1 per row.
- General k: replace 12 by k − 2 in (U) and (S); (Ue) and (So) do not depend on k.

These agree with docs/hZ2_block_analysis.md §4 in every sign and diagonal entry.
Spectra re-derived: M = N Nᵀ with NᵀN = 10 I + 2 J₇, so M has 24¹, 10⁶, 0³⁵. (Ue) reads
Q N = 4 J − 2 N, so Q = −2 on the 6-dimensional part of col(N) orthogonal to 1, and Q = 12
on 1. On ker M, Q² + Q = 12 gives {3, −4} with multiplicities 20, 15 from tr Q = 0. Σ: kernel
span{g_i} (dim 7); elsewhere {3, −4}, multiplicities 20, 15. Union: X has 12, 0⁷, (−2)⁶,
3⁴⁰, (−4)³⁰. Traces 0, 1008 = 84 · 12 and 840 = 6 · 140 check (140 = 231 − 7 − 84
triangles inside Δ).

### 1.5 Positive controls

- `python3 -I scripts/z2_bvls_positive_control.py`: every check True for Paley(9) and
  BvLS(243), spectra as in docs/hZ2_block_analysis.md §5 (log
  `scratch/hz2_verify/positive_control_baseline.out.txt`).
- Independent script `scratch/hz2_verify/independent_quotient_check.py` builds BvLS as
  Cay(F_243, ±⟨ζ⟩), ζ of order 11 (field construction, not the Golay code), chooses orbit
  representatives at random, and checks partner existence, reciprocity, "Q = 2 exactly at
  the partner", (U), (Ue), (S), (So) and G = (k−2) Π₀. All hold on both graphs. Five
  wrong variants ((U) with M(O,O) = 0, (U) with (k−4) I, (S) with +G, (S) with (k−4) I,
  (Ue) with 4 − [i ∈ e(O)]) are rejected on both graphs, so the checker is not vacuous.
  Status: EXPLORED.

## 2. Lead commits c74b17d, 9d164cc, cfc2ed5 (Conway/Z2PartnerStructure.lean)

Replay input: `git show cfc2ed5:Conway/Z2PartnerStructure.lean` copied to
`scratch/hz2_verify/lead/PartnerStructure_cfc2ed5.lean`, with an appendix that restates the
two GrandClassification additions of 9d164cc as primed copies (`Z2RemainingCnfUnsat'`,
`noInvolutionOneFixed_of_cnf17'`). rc 0, peak RSS 165 MB, audit stem
`feat-hz2-verifier_1792317015639035000`. Output: `lead/PartnerStructure_cfc2ed5.out.txt`.

| theorem | axioms |
|---|---|
| `pairAt_symm`, `pairAt_unique`, `pairAt_not_self`, `pairAt_right_orbit`, `pairAt_no_reuse` | [propext, Quot.sound] |
| `elementary_check`, `remainingSubcases_length` | [propext] |
| `subcase_excluded_of_reuse`, `elementary_subcase_excluded`, `subcase_excluded_of_remaining_cnf`, `noInvolution_of_subcase_exclusions`, `noInvolution_of_cnf17` | [propext, Quot.sound] |
| `noInvolutionOneFixed_of_cnf17'` (copy of the 9d164cc text) | [propext, Quot.sound] |

All PROVED (choice-free). Statements read from `#check`:

- `pairAt_unique`: `PairAt X u v → PairAt X u w → w = v ∨ w = flip84 v` (uniqueness of the
  partner orbit). `pairAt_symm`: `PairAt X u v → PairAt X v u` (reciprocity). Both match §1.4.
- `elementarySubcases` evaluates to (cn, y1, s) = (1,44,0), (1,44,1), (2,1,0), (2,1,2),
  (44,1,0), (44,1,44): in each case s is the orbit of y0 (= 0) or of cn_t. This is the list
  derived by hand in §1.4.
- `remainingSubcases` evaluates to the other 17 triples of `subcases`
  (c2: s ∈ {2,6,45,46,72}; c1: {3,4,24,25,26,44,60}; c0: {2,6,45,46,72}).
- `noInvolution_of_subcase_exclusions` takes graph-level exclusions of all 23 triples and
  concludes the body of `NoInvolutionOneFixed`; `noInvolution_of_cnf17` takes CNF
  unsatisfiability of the 17 remaining triples.

Limitations. The GrandClassification change of 9d164cc was replayed as a primed copy in the
audit file, not by building the lead's GrandClassification.lean. The six exclusions are
graph-level and independent of the six external DRAT certificates. The 17 refutations are
PENDING, so hZ2 is PENDING.

## 3. Track D commit cb86f80 (Conway/Z2Quotient.lean)

Replay input: `git show cb86f80:Conway/Z2Quotient.lean` →
`scratch/hz2_verify/trackD/Z2Quotient_cb86f80.lean`. rc 0, peak RSS 743 MB, stem
`feat-hz2-verifier_1792317277046399000`.

Axioms: 30 theorems [propext, Quot.sound] (including `quotient_U`, `quotient_Ue`,
`incidence`, `Q_mul`, `Q_two_unique`, `Q_row`, `Q_sq_row`); `Mq_diag`, `rep_check`,
`orb_check`, `e_check`, `kq_check` [propext]; `bool_or_true` none. All PROVED (choice-free).

Statements against §1.4:

- `quotient_U`: Σ_w Q(o,w) Q(w,o′) + Q(o,o′) + Mq(o,o′) = 12 [o = o′] + 4, under
  `ConwayAdj (block_A X)` and flip invariance. This is (U) with M = Mq; `Mq_diag` gives
  diagonal 2, as derived by hand.
- `quotient_Ue`: Σ_w E(v,w) Q(o,w) + 2 E(v,o) = 4, under `ConwayAdj (block_A X)` only. This
  is (Ue). Invariance is not needed because Q(o,·) is read off the row of `rep o`.
- `Q_two_unique`: every row of Q has exactly one entry 2 (partner uniqueness at quotient
  level).

Limitations. Only the even quotient was in cb86f80. The odd part (S), (So) was not in this
commit. Track D still has uncommitted changes to Z2Quotient.lean; they are not covered here.

## 4. Track C commit 60c6ba8 (Conway/Z2Twin.lean, scripts/z2_twin_controls.py)

Replay input: `git show 60c6ba8:Conway/Z2Twin.lean` →
`scratch/hz2_verify/trackC/Z2Twin_60c6ba8.lean` with an audit appendix. rc 0, stem
`feat-hz2-verifier_1792319580410916000`. Output: `trackC/Z2Twin_60c6ba8.out.txt`.

Axioms: `pair_unique`, `twin_not_case10`, `twin_of_no10`, `twin_iff_no_case10`,
`twin_iff_case2_all`, `noInvolution_iff_twin_split`, `cnfZ2T_sound`,
`noInvolution_of_cnf_twin`, `twinPair_cy0`, `orb_symm`, `orb_trans`, `orb_flip`, `pair_push`,
`twin_partnerAt`, `twin_check`, `type_check`: [propext, Quot.sound]. `cn_distinct`:
[propext]. `subcases10_length`: none. All PROVED (choice-free). The axiom sets claimed in
the docstrings of C's uncommitted follow-up agree with these outputs.

Statements:

- `Twin X := ∀ y, PairAt X y (twinPair y)`, `twinPair {p,u} = {p, tw14 u}` for p < u. The
  `#eval` table of all 84 values was checked by hand on the orbits {0,13} ↔ {1,12}: the twin
  orbit map is an involution on orbits and never maps an orbit to itself.
- `noInvolution_iff_twin_split`: hZ2 ⟺ (case 1 empty) ∧ (case 0 empty) ∧ (no twin residual).
  This is a split of the global problem. It does not say that every residual is twin.
- `twin_iff_no_case10`: "every residual is twin" ⟺ cases 1 and 0 are empty. So the twin
  property is not a weaker lemma than refuting cases 1 and 0; it is the same statement.
- `noInvolution_of_cnf_twin`: refutations of the 16 `subcases10` CNFs (c1 and c0) and of
  `cnfZ2T` imply hZ2. `cnfZ2T` = `cnfZ2 cn2` (963144 vars, 1897814 clauses) + 168 unit
  clauses (1897982 clauses). Four of the 16 triples ((2,1,0), (2,1,2), (44,1,0), (44,1,44))
  are kernel-excluded by `elementary_subcase_excluded` (§2), so a composed route needs 12 +
  1 = 13 CNF refutations. None exists. hZ2 is PENDING.
- 60c6ba8 has no DIMACS exporter for `cnfZ2T` and no lakefile target.

Proof check of `twin_of_no10` (read, not only compiled): for each y, `tabT` relabels so that
y0 ↦ orbit(y), cn2 ↦ orbit(twinPair y); the partner z of y0 in the relabelled residual is
not in orbit(y0) (zero diagonal, `X_self_flip`), is in orbit(cn2) (gives the twin pair of
y through `pair_push` and `pair_four`), or normalizes by `normTab` into case 1 or 0
(contradiction). The case analysis is exhaustive by `type_check`.

Controls: `python3 -I scripts/z2_twin_controls.py` at 60c6ba8 (run from an archive of that
commit, since the script loads `scripts/z2_bvls_positive_control.py` by relative path):
rc 0, every check passes on Paley(9) and BvLS(243). Output:
`trackC/z2_twin_controls_60c6ba8.out.txt`. Caveat: both controls are twin (every partner has
type 2, all twin bits 1), so the three "defect" checks are vacuous on both, and no check of a
non-twin configuration is exercised. The controls show only that the identities used are not
contradictory in the twin case. Status of the script results: EXPLORED.

## 5. Track B commits fb35ded, 7b5d87a (Conway/Z2Cases3.lean, Z2Cnf3.lean)

### 5.1 Kernel replay

`git show fb35ded:Conway/Z2Cases3.lean` → `scratch/hz2_verify/trackB/Z2Cases3_fb35ded.lean`
with an audit appendix. rc 0, peak RSS 1.38 GB, 24 s, stem
`feat-hz2-verifier_1792319770646640000`.

| theorem | axioms |
|---|---|
| `pair_symm`, `pairs_pull`, `level3`, `l3_check_s2/s6/s45`, `cnfZ2c_sound`, `no_sub_of_cnf3`, `no_c2_s2_of_cnf3`, `no_c2_s6_of_cnf3`, `no_c2_s45_of_cnf3`, `noInvolution_of_cnf3` | [propext, Quot.sound] |
| `allPairs_two`, `sv_pairs`, `y2_pairs`, `hard3_cases` | [propext] |
| `eval_two_units`, `hard3_sub`, `subcases3_length` | none |

All PROVED (choice-free); each docstring states the same set.

### 5.2 Statements and logic

- `level3 L y2 reps tab hchk`: from `FlipConway X` and `AllPairs X L` it produces a relabelled
  X′ with `FlipConway X′`, `AllPairs X′ L` (the same list L) and `PairAt X′ y2 r` for some
  r ∈ reps. `pairOK` lets the relabelling permute the pairs of L and swap the two orbits of
  a pair. Because the conclusion keeps the literal list L, the parent hypotheses
  `PartnerAt X′ cn2` and `PairAt X′ y1c2 s` survive. This is the point at which `level2`
  would have been insufficient, and the code handles it.
- `no_c2_s{2,6,45}_of_cnf3` conclude `¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 s`.
  This is a graph-level exclusion and exactly the premise shape of the lead's
  `noInvolution_of_subcase_exclusions` (§2). Child UNSAT does not give parent-CNF UNSAT,
  and B's docstring says so. These conclusions must not be fed into CNF-level premises such
  as those of `noInvolution_of_cnf17`.
- `#eval` (Lean-evaluated, EXPLORED; not kernel-certified): (cn2, y1c2) = (1, 44); y2 = 3 {0,5}, 7 {0,9}, 72 {8,10} for s = 2, 6, 45;
  `hard3` = (1,44,2), (1,44,6), (1,44,45). Each y2 is outside the orbits of y0, cn2, y1c2
  and s (all 12 `inOrb` tests false).
- Representatives on a distinguished orbit: s2 {0, 2, 44}, s6 {0, 6, 44}, s45 {0}, seven in
  total. The orbit of cn2 never appears as a representative. A relabelling that swaps the
  orbits of y0 and cn2 (for s2, s6 the transposition of points 2, 3) sends it to r = 0, and
  for s45 the stabilizer also exchanges the two pairs. By partner uniqueness
  (`pairAt_no_reuse`, §2), each of the seven configurations has no residual. The
  exclusion is not formalized on B's branch. A composed route would need 14 second-level
  CNFs plus 25 children, against 20 + 32 in `noInvolution_of_cnf3`.

### 5.3 Independent export

I exported from a clean archive of fb35ded (`git archive`, `.lake` cloned from the baseline
cache), not from B's working tree:

    python3 .../hz2_serial.py lake build z2cnf3        # rc 0, stem f_b_fb35ded_1792319804908552000
    python3 .../hz2_serial.py lake exe z2cnf3 <dir>    # rc 0, stem f_b_fb35ded_1792319830155441000
    python3 .../hz2_serial.py lake exe z2cnf2 <dir>    # rc 0, stem f_b_fb35ded_1792319846428021000

`scratch/hz2_verify/trackB/check_children.py` was written for this audit and shares no code
with `scripts/z2_cases3.py`. It takes the unit literals from a Lean-evaluated `#eval` of
`cnfZ2c … .drop (cnfZ2b …).length` (compiled evaluation, not a kernel certificate), not
from B's formula. Result
(`check_children_fb35ded.out.txt`): for all 32 children, file = parent with header
clause count + 2 followed by the two Lean-evaluated units, byte for byte; all 32 sha256
equal `proofs/z2_cases3/cnf3_sha256.txt`; the three parents equal
`proofs/z2_cases/cnf_sha256.txt`. All 23 freshly exported parents match the baseline
table (`parents23_fb35ded.out.txt`). 0 mismatches.

This settles the provenance gap in `proofs/z2_cases3/provenance.txt`. That file says the s2
and s6 children were exported before the docstring-only commit. The re-export at the
committed source gives the same hashes. I deleted the exported files after hashing; the
hash lists are `children32_sha256.txt` and `parents23_sha256.txt`.

### 5.4 Status

Lean side PROVED (choice-free) as implications. The 32 child CNFs are exported and their
identity is verified; refutation PENDING, and no SAT run exists. hZ2 PENDING.

## 6. Track D commit a571cba (odd quotient, QuotientSystem)

Replay input: `git show a571cba:Conway/Z2Quotient.lean` →
`scratch/hz2_verify/trackD/Z2Quotient_a571cba.lean` with an appendix. rc 0, peak RSS 1.10 GB,
stem `feat-hz2-verifier_1792319991750842000`. Output `trackD/Z2Quotient_a571cba.out.txt`.
(An earlier run of the same file failed only because of a misnamed identifier in my
appendix, stem `…_1792319967674913000`; that run is superseded.)

Axioms (53 `#print axioms` lines): `rep_check`, `orb_check`, `e_check`, `kq_check`,
`kg_check`, `Mq_diag` [propext]; `bool_or_true` none; `sumI_congr` [Quot.sound]; all
others, including `quotient_S`, `quotient_So`, `Sg_range`, `Q_one_iff`, `quotient_forward`,
`noInvolution_of_noQuotient`, [propext, Quot.sound]. All PROVED (choice-free); this agrees
with the table in docs/hZ2_quotient.md at a571cba. The cb86f80 caveat on missing
docstrings and prints for the helpers is resolved: every helper has both.

Signs and diagonals against §1.4:

- `Sg X o o′ = X(rep o, rep o′) − X(rep o, τ rep o′)` and `g i o = [2i ∈ rep o] − [2i+1 ∈ rep o]`.
  The `#eval` table (EXPLORED) shows, e.g., {0,2} ↦ (1, 1, 0, …), {0,3} ↦ (1, −1, 0, …).
- `quotient_S`: Σ² + Σ = 12 [o = o′] − G (Int). This is (S): sign −G, diagonal 12.
  G(o,o) = 2 for all 42 o and G² = 12 G on all 42 × 42 entries (G = 12 Π₀, as derived by
  hand) were observed with `#eval` only. EXPLORED; no kernel theorem states them.
- `quotient_So`: Σ_w g_i(w) Σ(o,w) = 0, needing only `ConwayAdj (block_A X)`. This is (So).
- `Q_one_iff`: Q = 1 ⟺ Σ ≠ 0; `Sg_range`: Σ ∈ {−1, 0, 1}, and Σ = 0 where Q = 2.
- `QuotientSystem Q S` is the conjunction of 11 properties, each one a conjunct produced by
  `quotient_forward`: Q ≤ 2, zero diagonal, symmetry, row sum 12, (U), (Ue), the range of
  S, symmetry of S, (S), (So), and Q = 1 ⟺ S ≠ 0. `Mq` has diagonal 2 (kernel theorem
  `Mq_diag`). Its symmetry was observed with `#eval` only (EXPLORED).

Scope: `noInvolution_of_noQuotient : (¬ ∃ Q S, QuotientSystem Q S) → hZ2` is one-directional.
A solution of `QuotientSystem` would not give a residual, and the converse is not
claimed. No QuotientSystem is refuted, so hZ2 is PENDING. The positive controls satisfy the
k-analogue of these equations (§1.5), so a refutation must use k = 14.

## 7. Track B commit b774e23 (Conway/Z2Cases3Reuse.lean)

b774e23 imports `Conway.Z2PartnerStructure`, a lead-owned file that is not on B's branch.
Replay tree: the clean fb35ded archive of §5.3, overlaid with `git archive b774e23` and
`git show cfc2ed5:Conway/Z2PartnerStructure.lean` (sha256 `6a2c1045…a2d48`, identical to the
file at lead HEAD 96e6880). `lake build Conway.Z2PartnerStructure` rc 0 (stem
`f_b_fb35ded_1792320044803289000`); `lake env lean -M2048 -j1` on a copy with an audit
appendix rc 0 (stem `f_b_fb35ded_1792320048939426000`). Output
`trackB/Z2Cases3Reuse_b774e23.out.txt`.

Axioms: `not_reuse3`, `no_sub_of_cnf3r`, `no_c2_s{2,6,45}_of_cnf3r`,
`noInvolution_of_cnf14_25` [propext, Quot.sound]; `reps3r_vals`, `mem_reps3r`,
`subcases3r_length`, `hard3_remaining`, `remaining14_length` [propext]. All PROVED
(choice-free). The docstrings state the same sets.

Statements:

- `not_reuse3`: in a residual where all pairs of L hold and `PairAt X y2 r`, `reuse3 L y2 r` is
  false. `reuse3` is true when, for some pair p of L, y2 lies outside both orbits of p and
  r lies on one of them. This is `pairAt_no_reuse` lifted to the list.
- `#eval` (EXPLORED) of the excluded children gives (s, r) = (2,0), (2,2), (2,44), (6,0), (6,6), (6,44),
  (45,0). These are the seven I derived by hand in §5.2.
- `remaining14` = c2: s ∈ {46, 72}; c1: {3, 4, 24, 25, 26, 44, 60}; c0: {2, 6, 45, 46, 72}.
- `noInvolution_of_cnf14_25`: CNF refutations of `remaining14` (14) and of `subcases3r` (25)
  imply the body of `NoInvolutionOneFixed`. The proof goes through the lead's
  `noInvolution_of_subcase_exclusions`. For each of the 23 subcases it uses the elementary
  exclusion, the graph-level third-level exclusion (for `hard3`), or `cnfZ2b_sound`. It
  never turns a child refutation into a parent-CNF refutation.

Limitations. The module builds only after Z2PartnerStructure.lean is integrated. The 39 CNF
refutations are PENDING, so hZ2 is PENDING.

## 8. Track A commit 8035c1f (remote snapshot, six level-2 certificates)

Checked from the committed files under `proofs/z2_cases/remote_snapshot_20261018/`:

- For each of Z2_c2_s0, Z2_c2_s1, Z2_c1_s0, Z2_c1_s2, Z2_c0_s0, Z2_c0_s44, `*.solver.log` has
  the status line `s UNSATISFIABLE` and `*.check.log` ends in `s VERIFIED`. The only other
  drat-trim lines are "backward mode ignores deletion of (pseudo) unit clause" warnings.
  These do not affect soundness of an UNSAT check.
- `run_one.sh` runs drat-trim on the same `$D/$N.cnf` whose sha256 is logged at START. The six
  START hashes in `status.log` equal my own fresh export (§5.3, `parents23_sha256.txt`, a
  clean fb35ded tree) and `proofs/z2_cases/cnf_sha256.txt`.
- The other six runs have no `s` line: Z2_c2_s2, s6 and s45 timed out (rc 124), and
  Z2_c2_s46, s72 and Z2_c1_s3 got SIGTERM (rc 143). All six are EXPLORED. A records the same.

Local core check (`scratch/hz2_verify/trackA_core_check.py`, my own DPLL and parser;
output `trackA_core_check.out.txt`). Status: EXPLORED. Running it was a protocol error; see
§12. I re-exported the six CNFs with `lake exe z2cnf2` (rc 0, `trackA_export_z2cnf2.out.txt`;
hashes as above). The script reported that every clause of the committed drat-trim core
occurs in the Lean export and that the core alone is unsatisfiable (core sizes 52, 52, 4,
4, 53, 16). This homemade check certifies nothing under the repository rules. Certification
of these CNFs rests on the solver and drat-trim logs. My earlier wording ("unsatisfiable by
a check that does not use the DRAT files") was wrong and is withdrawn. Hand reading of the
4-clause core of Z2_c1_s0: x({0,2},{0,4}) = 1 (case 1), x({0,3},{0,2}) = 1 (the subcase),
and the NF counter "exactly one Δ-neighbour of {0,2} through point 0". Both {0,4} and {0,3}
contain point 0, a contradiction. This agrees with A's
`core_decode_20261018/Z2_c1_s0.decode.txt`.

Status: the six CNFs are PROVED at CNF scope (CaDiCaL `s UNSATISFIABLE`, drat-trim
`s VERIFIED`). The same six graph configurations are also kernel-excluded by
`elementary_subcase_excluded` (§2), so the certificates are not needed for any route. hZ2
PENDING. Not checked: A's uncommitted `docs/hZ2_certificates.md` and `proofs/z2_cubes/*`
(A2_0037 decode). A2_0037 is a single cube leaf. Its UNSAT says nothing about the parent
Z2_c2_s2 unless all leaves of the tree are refuted (`unsat_of_cubes`).

## 9. Lead note scratch/twin_obstruction_candidate.md (all-twin obstruction)

Input: the lead's untracked note, snapshot `scratch/hz2_verify/lead/twin_obstruction_candidate_snapshot.md`
(sha256 `3ee223ae…ba5e1`), and `scratch/TwinParity.lean` (local Boolean step only).

### 9.1 Hand check

Notation: 42 orbits = 21 edge pairs × 2; P = mate (the other orbit over the same edge pair);
all-twin means Q(x, Px) = 2 for every x (C's `Twin` with `PairAt`). Inputs used: (U), (Ue),
symmetry, zero diagonal, `Q_two_unique` (all PROVED in D's a571cba / cb86f80).

1. (Ue) at v ∈ e(x): Σ_{w ∋ v} Q(x,w) = 4 − 2 = 2, already used up by w = Px. So Q(x,z) = 0
   for every z ≠ Px whose edge pair meets e(x). The rest of the row, 12 − 2 = 10, lies on the
   C(5,2) = 10 disjoint edge pairs. Correct.
2. (U) at (z, Pz), off-diagonal with M = 2 and Q = 2: (Q²)(z, Pz) = 4 − 2 − 2 = 0. So no x has
   Q(x,z) = Q(x,Pz) = 1, and each disjoint edge pair carries at most 1 of row x. 10 pairs and
   sum 10 give exactly 1 each, for x and for Px. Column sums are ≤ 1 by the same argument
   applied to z, so each 2 × 2 block is a permutation matrix. Q = H + 2P, with H a 2-lift of
   KG(7,2) and HP = PH. Correct. This is the only step that uses m = 7: 2(m − 2) = C(m − 2, 2)
   holds only for m = 7 (and trivially for m = 2).
3. Off-diagonal (U) with Q = H + 2P, P² = I, HP = PH: H² + 4HP + H + 2P + M = 4 off the
   diagonal. For disjoint base pairs this gives H²(x,y) = 3 H(x,y), using H(x,Py) = 1 − H(x,y).
   With edge signs σ, the lifts of a common neighbour c (there are 3) agree for x and y
   iff σ(a,c) = σ(a,b) + σ(b,c). This is the same condition whether H(x,y) = 1 or 0, so every
   KG(7,2) triangle is balanced. Correct.
4. For a = {0,1}, b = {0,2}: M = 1, H(x,y) = H(x,Py) = P(x,y) = 0, so H²(x,y) = 3. The six
   common base neighbours are the 2-subsets of {3,4,5,6}, and complementary pairs {z,w} form
   triangles with both a and b. Adding the two balance equations gives σ(a,z) + σ(b,z) =
   σ(a,w) + σ(b,w), since σ is symmetric (a 2 × 2 permutation matrix is its own transpose).
   So the agreements over z and over w are equal. H²(x,y) is even, which is impossible.
   Correct.

I found no error. Under these inputs the argument shows that no flip-invariant Conway
residual is all-twin.

### 9.2 Machine checks (EXPLORED)

- `twin_obstruction_controls.py` (output `.out.txt`): both controls are all-twin. On Paley(9)
  and BvLS(243) the generic steps hold: the support statement of step 1, remaining row sum
  2(m − 2), no other entry 2, (Q²)(z, Pz) = 0, at most one 1 per block row, the generic form
  H² + 2H(x,Py) + 2H(Px,y) + H = 4 at disjoint pairs, and H²(x,y) = 3 at intersecting pairs.
  Saturation fails for BvLS (18 vs 36). There every one of the 1980 ordered disjoint blocks
  has exactly one 1, so it is a partial permutation, not a permutation. The controls
  therefore do not contradict the argument, and they cannot exercise steps 2-4.
- `twin_obstruction_synthetic.py` (output `.out.txt`): it builds every structure that step 2
  allows for m = 7 (Q = H + 2P, H a signed 2-lift of KG(7,2)). For 200 random σ, 200 random
  coboundaries and σ = 0: row sum 12, row-square sum 14, symmetry and (Ue) always hold.
  (U) at disjoint pairs holds iff all 105 triangles are balanced. (U) fails at some
  intersecting pair in every sample. For balanced σ the observed values of H²(x,y) at
  intersecting pairs are only 0 and 6.

### 9.3 What it would and would not give

- Status: PENDING. The derivation is by hand, and no Lean statement or graph-to-quotient bridge
  for the twin case exists. `TwinParity.lean` covers only the final Boolean parity step.
- A Lean proof of `¬ ∃ X, FlipConway X ∧ Twin X` would need: `Twin X` ⇒ Q(o, mate o) = 2 for
  all 42 o; steps 1-2 from `quotient_Ue`, `quotient_U` and `Q_two_unique`; step 3 at the
  three triangles used; step 4 at one fixed pair (x over {E0,E1}, y over {E0,E2}). Only finitely
  many quotient entries are involved.
- With it, C's `noInvolution_iff_twin_split` gives hZ2 ⟺ (case 1 empty) ∧ (case 0 empty).
  Case 2 then needs no CNF: no `cnfZ2T`, no Z2_c2_s* subcase, and none of B's 25 children.
  The CNF obligations would be the 12 non-elementary subcases of cases 1 and 0:
  c1 s ∈ {3, 4, 24, 25, 26, 44, 60}, c0 s ∈ {2, 6, 45, 46, 72}. None is refuted. Z2_c1_s3 was
  stopped by SIGTERM after about 1 h, and the other 11 were never started. As the note says, it
  does not exclude normalized case-2 configurations one by one. A non-twin residual in case 2
  at y0 normalizes into case 1 or 0 at another vertex (`twin_of_no10`).

## 10. Track C commits c430849 and 181cdcd

- c430849 changes only docstrings and adds `#print axioms` lines. With comments and
  `#print` lines stripped, Conway/Z2Twin.lean at c430849 is identical to 60c6ba8. The
  docstring axiom sets (cn_distinct [propext], subcases10_length none, the rest [propext,
  Quot.sound]) agree with my replay of 60c6ba8 (§4). No re-run was needed.
- 181cdcd merges D's cb86f80 into C's branch. Conway/Z2Quotient.lean there has sha256
  `4c69a594…81330`, identical to cb86f80 (§3). a571cba is a descendant of cb86f80, so
  integrating a571cba after this merge needs no manual resolution of that file.

## 11. All-twin obstruction in Lean: C 684797a..54ceb26 (Z2NoTwin), D 73aef4d (Z2TwinQuotient)

Both commits formalize the argument of §9. Each was replayed from a clean `git archive` of
the commit with a cloned baseline `.lake`. In each tree I built the imports with one
`lake build` per module, then ran `lake env lean -M2048 -j1` on a copy with an audit
appendix.

### 11.1 C, Conway/Z2NoTwin.lean at 54ceb26

Builds `Conway.Z2Quotient` (cb86f80 version, merged on C's branch) and `Conway.Z2Twin` rc 0
(stems `f_c_tree_1792321668427712000`, `…676608840000`). Replay rc 0, stem
`f_c_tree_1792321694564616000`, output `trackC/Z2NoTwin_54ceb26.out.txt`. 48 theorems
[propext, Quot.sound], including `no_twin`, `noTwin`, `twin_iff_noResidual`,
`noInvolution_iff_case10`, `noInvolution_of_cnf10`, `closure`, `sB_one`, `Q_mate`.
`pair_check`, `meet_false_e1` and `sum21` are [propext]; `ff` has no axioms. The docstrings
agree. No `sorry`, `native_decide`, `axiom` or `implemented_by` appears in Z2NoTwin, Z2Twin or
Z2Quotient.

Statements:
- `noTwin : ¬ ∃ X, FlipConway X ∧ Twin X`, with C's `Twin` (§4) unchanged. PROVED (choice-free).
- `Q_mate : Twin X → ∀ o, Q X o (mt o) = 2` is the bridge from `Twin` to the quotient.
  `mate_check` checks in the kernel that orbit 2c+1 is the twin orbit of 2c. The `#eval` (EXPLORED) of
  `rep (lo c)`, `rep (hi c)` gives {2i, 2j} and {2i, 2j+1} over edge pair {E_i, E_j} for all
  21 c.
- `noInvolution_iff_case10`: hZ2 ⟺ (case 1 empty) ∧ (case 0 empty).
  `noInvolution_of_cnf10`: refutations of the 16 `subcases10` CNFs imply hZ2. Four of
  the 16 are elementary (§2), so a composed route needs 12 CNF refutations. None exists.
- Proof route: C does not use the row-sum saturation of the note. `sB_one` derives "exactly
  one neighbour over each disjoint edge pair" from (Ue) at an edge v ∉ e(o): the 4 edge pairs
  through v that avoid e(o) carry the total 4. This also uses m = 7 (4 = 7 − 3).
  `closure` is (U) at (o, ch o c): three common neighbours over the three edge pairs
  disjoint from both. This is the triangle condition. `no_twin` applies (U) at orbits 0
  ({0,2}) and 2 ({0,4}), with the six edge pairs 15-20 inside E3..E6 paired as (15,20),
  (16,19), (17,18). I checked by hand that this matches §9.1 steps 1-4.

Integration check. C compiled against the cb86f80 Z2Quotient. I replaced it with a571cba
(which adds `Z2Quotient.G`, `g`, `sumI`; C defines its own `Z2NoTwin.G`), rebuilt, and ran
Z2NoTwin: rc 0, same 48 + 4 axiom lines (stem `f_c_tree_1792321780817185000`, output
`trackC/Z2NoTwin_54ceb26_vs_Z2Quotient_a571cba.out.txt`). No name clash.

Controls at 54ceb26 (`scripts/z2_twin_controls.py` was changed in 684797a): rc 0, 52 checks
pass on Paley(9) and BvLS(243) (`trackC/z2_twin_controls_54ceb26.out.txt`). The new step-3/4
inputs are vacuous on Paley(9). On BvLS, saturation fails (18 vs 36), and triangle closure
holds in 5940 of 41580 instances, consistent with §9.2. EXPLORED.

### 11.2 D, Conway/Z2TwinQuotient.lean at 73aef4d

`lake build Conway.Z2Quotient` rc 0; replay rc 0, stem `f_d_tree_1792321750002818000`,
output `trackD/Z2TwinQuotient_73aef4d.out.txt`. 33 theorems [propext, Quot.sound] (including
`no_twinQ`, `no_twin_residual`, `sat`, `tri`, `mate_twin`). `bm_diag`, `wit_ok`, `rowB_sum`,
`triB_sum`, `low_meet`, `high_free`, `bm_facts` and `sum21_tail` are [propext]. The docstrings
agree. (The first run failed only on an identifier in my appendix, stem
`…1737795840000`; superseded.)

Statements: `no_twinQ : TwinQ X → False`, where `TwinQ X` = `ConwayAdj (block_A X)` ∧
flip invariance ∧ ∀ o, Q X o (mate o) = 2. `no_twin_residual` takes the same hypothesis on
representatives. D follows the note literally, with saturation from row sum 12 = 2 + 10.
D's file does not contain the bridge from C's `Twin`. C's `Q_mate` supplies it.

### 11.3 Verdict

Both are correct formalizations of the same statement, PROVED (choice-free). C's file
subsumes D's for integration, since it has the `Twin` bridge and the hZ2 consequences.
Integrating both is harmless: different namespaces, and no clash found. The proof does not
discharge hZ2. Cases 1 and 0 remain PENDING. After this, `cnfZ2T`, the seven Z2_c2_* subcases
and B's third-level children are no longer needed for hZ2, though they remain valid
implications.

## 12. Corrections and protocol record (2026-10-18)

1. `#eval` is compiled evaluation. It is not a kernel certificate. Earlier wording in §5.3
   ("kernel `#eval`", "kernel-computed units") was false according to the current state of
   the repository, and I have corrected it. Every `#eval` observation in this document,
   including §1.2, §4, §5.2, §6, §7 and §11, is EXPLORED unless a named kernel theorem
   (`decide +kernel`) states the same fact. The byte-level export comparisons in §5.3 stay
   valid as file comparisons. The unit literals they compare against are Lean-evaluated.
2. Local DPLL runs on the Mac. The repository rule forbids SAT on the Mac, with no
   small-core exception.
   - `scratch/hz2_verify/trackA_core_check.py` ran once on the six level-2 drat-trim cores.
     It finished about 2026-10-18T12:42:53+02:00 (mtime of its output), took 39 s
     wall-clock, and its output is `scratch/hz2_verify/trackA_core_check.out.txt`
     (committed in e99d387). No other log exists. The command line and timing are in this
     document, §8. Its result is EXPLORED and is not used for any status.
   - `scratch/hz2_verify/trackA_cube_core_check.py` (core of cube leaf A2_0037) started at
     about 2026-10-18T13:11:42+02:00. I killed it at 2026-10-18T11:21:52Z (13:21:52 CEST),
     after the lead's instruction, without a result. Its output file
     `trackA_cube_core_check.out.txt` is empty. The exported Z2_c2_s2.cnf it read (sha256
     `316111ed…`, export log `trackA_cube_export.out.txt`) was deleted afterwards. No further
     local DPLL/SAT check will be run.
   - The numerical scripts of §1.5, §4, §9.2 and §11 evaluate given matrices. They do not
     search for assignments. They are EXPLORED.
3. A 28b0b5e, Lean-side input of the A2_0037 check: `trackA_cube37.lean` evaluates line 37
   of `Cube.treeA2.cubes` (1298 cubes) with `#eval`: 37 literals, equal to the cube in the
   omarchy `status.log` MAKE line (output `trackA_cube37.out.txt`, EXPLORED). The certificate
   status of A2_0037 rests on its solver log (`s UNSATISFIABLE`) and drat-trim log
   (`s VERIFIED`, rechecked by A). It is one leaf of 1298 and does not refute Z2_c2_s2.
   After `noTwin` (§11), no case-2 subcase is needed for hZ2.
