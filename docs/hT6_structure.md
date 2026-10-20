# hT6: structure of a T-T pair (2026-10-19)

Setting: `SysT6 n G` (Conway/Z3FpfT6.lean), n ≤ 5. Orbits 0..32 of a fixed-point-free
order-3 automorphism; triangle orbits are 0..5 (`Tri6`). Vertex (0,0) is adjacent to
(0,1), (0,2) and to (j,0) for j ∈ P n = T-block [1, n] ∪ N-block [6, 17-n] (`Row0T6`).
σ is the shift-0 perfect matching on P n (`lemA`, `partner`); `cp n b` is its normal
form (`T6S.sigma_normal`), with b T-N pairs and (n-b)/2 T-T pairs
(i, i + (n-b)/2), i ∈ (b, b + (n-b)/2]. B t j = number of shifts s with S t j s.

Notation: W = [n+1, 5] (triangle orbits not adjacent to 0, |W| = 5 - n);
F = [18-n, 32] (far orbits, |F| = 15 + n); Cov n = W ∪ F, |Cov n| = 20.

## 1. Row of a T-T paired triangle orbit (PROVED, Lean)

Let t1, t2 be in the T-block with S t1 t2 0. For t ∈ {t1, t2}, t' the other:

- B t t = 2 (triangle), B t 0 = 1 (`Row0T6`), B t t' = 1 (`off_shift` for s ≠ 0);
- B t k = 0 for every other k in the T-block (`S0_iff` at shift 0, `off_shift` otherwise);
- B t k = 0 for k in the N-block (`no_edge_N`).

The row sum 14 gives  Σ_{j ∈ Cov n} B t j = 10   (`T6C.cmass`).

## 2. Exact cover (PROVED, Lean)

For j ∈ Cov n, j ∉ {0, t1, t2}, so `count_le_one` with `excl_same`/`excl_cross` gives
B t1 j + B t2 j ≤ 1. Summing over the 20 orbits of Cov n:

  20 = 10 + 10 = Σ_{Cov} (B t1 j + B t2 j) ≤ |Cov n| = 20.

Hence equality in every term (`T6C.tt_cover`):

  for every j ∈ W ∪ F:  B t1 j + B t2 j = 1.

The argument uses only the degree 14 and the λ = 1 / μ = 2 equations, not `CountT6`.
It holds for every n ≤ 5.

Relation to `T6P.tt_pair_n_ge3`: Σ_F (B t1 j + B t2 j) = 20 - Σ_W (...) = 15 + n, so
imass t1 + imass t2 = 15 + n. With `CountT6` (imass t ≥ 12 - n), 2(12 - n) ≤ 15 + n,
which is the old bound. The bound is tight at n = 3 for both counts. At n = 4 and
n = 5 the old bound has slack (16 ≤ 19, 14 ≤ 20), but the exact cover is still forced.

What equality forces at n = 3 (case (3,1), pair (2,3)): imass 2 = imass 3 = 9;
each of the orbits 4, 5 meets exactly one of 2, 3; with `CountT6` (imass ≥ 9), 2 meets
exactly one of 4, 5 and 3 meets the other. Every far orbit 15..32 meets exactly one of
2, 3, in exactly one shift. This fixes no single variable (it is an exactly-one
constraint), and it does not contradict (3,1) by itself.

(3,3) has no T-T pair, so this section says nothing about it. For a T-N pair (t, k) the
analogous count is Σ_{j ∈ Cov n} B t j · B k j = 2 (the common neighbours of (t,0)
and (k,1), (k,2)): `T6Links.tn_link`, PROVED (choice-free) in Conway/Z3FpfT6Links.lean.
It is quadratic; the paper analysis derived no bound from it. EXPLORED (paper only).

Two T-T pairs ((4,0): (1,3), (2,4); (5,1): (2,4), (3,5)): for t ∈ pair A, u ∈ pair B,
Σ_{j ∈ Cov n} B t j · B u j = 5 from μ((t,0),(u,s)) = 2: `T6Links.tt_disjoint_link`,
PROVED (choice-free). Checked consistent at n = 5 (10 / 10 / 10 / 10 split of 20 far
orbits); no contradiction found. EXPLORED (paper only).

## 3. CNF consequence (PROVED as an implication, Lean)

`CnfT6C.coverClauses n b`: for each T-T pair (i, i') of `cp n b` and each j ∈ Cov n the
6-literal clause  S i j 0 ∨ S i j 1 ∨ S i j 2 ∨ S i' j 0 ∨ S i' j 1 ∨ S i' j 2.
The at-most-one half is already implied by the local equations in `cnfT6L`. The
at-least-one half is a global counting fact that CDCL does not derive cheaply.
20 clauses per T-T pair (`coverClauses_length`, indexed by `casesT6S`): (2,0), (3,1), (4,2),
(5,3) get 20; (4,0), (5,1) get 40; (0,0), (1,1), (2,2), (3,3), (4,4), (5,5) get none. The
exporter skips (2,0), already refuted at CNF scope, so it writes 11 files.
`cnfT6C n b = cnfT6S n b ++ coverClauses n b`; soundness and bridge in
Conway/Z3FpfT6Cover.lean. `GrandClassification.Z3FpfT6CnfUnsat` accepts the cnfT6C cases
of a level n as a fourth alternative. The refutations of these CNFs are PENDING.

## 4. SAT status (2026-10-19)

omarchy, ~/conway_kit/t6c_triage_20261019: the five cases with cover clauses, (3,1), (4,0),
(4,2), (5,1), (5,3), CaDiCaL 1.9.5 without DRAT, 6 h limit, started 18:43. At 5 h no case
had a verdict. Any verdict of this run is EXPLORED; an UNSAT case needs a DRAT rerun and
drat-trim `s VERIFIED`. The six cases without a T-T pair are byte-identical to cnfT6S;
(0,0), (1,1), (2,2), (3,3) ended `s UNKNOWN` after 48 h (t6s_lean_20261017); (4,4), (5,5)
ended `s UNKNOWN` after 6 h (t6s_triage_20261018) and were stopped after 3 h of a 48 h run.

## 5. N-row (PROVED, Lean; no case excluded)

For every orbit `k` of the N-block, `T6N.n_cov_mass`: the row sum 14 leaves mass 10 on
`Cov n`. The shift-1 and shift-2 out-neighbours of `k` lie in the N-block (`out1`, `out2`,
`shift1_pred_N`), and `S_TN` / `S_TT` kill every nonzero shift between the T-block and the
N-block and between two T-orbits. With `lemC`, twelve rows of mass 10 are twenty orbits of
mass 6. The two counts agree. No case of `casesT6S` dies.

`CnfT6N.cnfT6N n b` appends those negative units to `cnfT6C n b`. Added units, by
`offUnits_length`: `(0,0)` none; `(1,1)` 22; `(2,0)` and `(2,2)` 42; `(3,1)` and `(3,3)` 60;
`(4,0)`, `(4,2)`, `(4,4)` 76; `(5,1)`, `(5,3)`, `(5,5)` 90. Axioms of `n_cov_mass`,
`cnfT6N_sound`, `no_sysT6_of_cnfN` and `conway_no_z3_fpf_t6_of_cnfN` are
`[propext, Quot.sound]`; `offUnits_length` is `[propext]`. The refutations are PENDING.

