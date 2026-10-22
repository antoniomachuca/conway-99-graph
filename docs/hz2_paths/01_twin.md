# Path 1. Is the twin property forced at k = 14?

Date: 2026-10-21. Scope: the claim in docs/hZ2_block_analysis.md §6 and §7c. No Lean, no solver, no change to any other file.

The twin property at the fixed vertex a says that for any two non-adjacent neighbours p and u of a, the far vertex {p, u} is adjacent to {p, u'}, where u' is the twin of u. In the star maps of §7b this is μ_p = t on the 12 points of N_p. By docs/hZ2_twin.md §2, the same statement for every p is equivalent to every partner orbit being the mate. `Z2NoTwin.noTwin` already shows that no flip84-invariant Conway residual is twin. If the property were forced, that theorem would give hZ2.

It is not forced. A local pair of fixed-point-free involutions at k = 14 satisfies every identity this pass could close, and is not the twin map. hZ2 stays PENDING.

## What was tested

Around one matching edge the data are two fixed-point-free involutions μ_p and ν̃_p of the same 12 points. The twin map t is the fixed pairing of those points into the other six matching edges. The known consequences of λ = 1 and μ = 2, recorded in docs/hZ2_block_analysis.md §7b and docs/hZ2_twin.md §2, are:

- μ_{p'} = t μ_p t and ν̃_{p'} = t ν̃_p t.
- ν̃_p(u) = u' if and only if μ_u(p) = p'. This is one bit, read from either side.
- The orbit of {p, u} meets the star of p in its partner if and only if μ_p(u) = ν̃_p(u). The resulting quotient entry is 2 when they agree and is two 1's, on α(μ_p(u)) and α(ν̃_p(u)), when they do not.
- Agreements come in pairs. For each edge i the number of edges j with a(i → j) = 0 lies in {0, 2, 3, 4, 6}, and the same holds for each column, because ν̃_i is an involution as well.

The k = 14 input is the diagonal of (U): each row of Q sums to 12 and the sum of squares is 14, so the row has one entry 2 and ten entries 1. Off the diagonal, (U) says (Q²)[o, o'] + Q[o, o'] + M[o, o'] = 4. (Ue) says the sum of Q over the orbits through an edge v is 2 or 4 according as v lies in e(o) or not. These are the equations `quotient_U` and `quotient_Ue` of Conway/Z2Quotient.lean. The signed forms (S) and (So) were checked as intervals on the same partial matrix. They did not tighten it.

Paley(9) and BvLS(243) are all-twin, so they satisfy the property and cannot kill a non-twin candidate. They were not used as a screen.

The calculation is a finite enumeration of involutions and bound propagation on the 42 by 42 partial quotient. Status of that calculation: EXPLORED. It is not a kernel proof.

## A local configuration that is not twin

Label the 12 points 0, …, 11 so that t is the pairing (0 1)(2 3)(4 5)(6 7)(8 9)(10 11). At one endpoint p of a matching edge, take

```
μ = (0 2)(1 3)(4 5)(6 7)(8 9)(10 11)
ν = (0 1)(2 3)(4 5)(6 7)(8 10)(9 11)
```

Both are fixed-point-free involutions. μ(0) = 2 and t(0) = 1, so {p, 0} is not adjacent to {p, 1}. The twin property fails at this star.

On the 12 orbits α(x) the quotient entries inside the star are:

| x | targets | Q |
|---|---|---|
| 0 | 1 and 2 | 1, 1 |
| 1 | 0 and 3 | 1, 1 |
| 2 | 0 and 3 | 1, 1 |
| 3 | 1 and 2 | 1, 1 |
| 4 | 5 | 2 |
| 5 | 4 | 2 |
| 6 | 7 | 2 |
| 7 | 6 | 2 |
| 8 | 10 and 9 | 1, 1 |
| 9 | 11 and 8 | 1, 1 |
| 10 | 8 and 11 | 1, 1 |
| 11 | 9 and 10 | 1, 1 |

Each row sums to 2, which is (Ue) at the edge of p: the twelve orbits through that edge are exactly this star. No row has two entries equal to 2. Rows 4, 5, 6, 7 have sum of squares 4. The global budget then asks for ten 1's outside the star. The other eight rows have sum of squares 2, so the outside of each such row is one 2 and eight 1's. Both remainders are nonnegative and fit in the thirty orbits off this edge. Inside the star, (Q²) is 0 for every pair except four pairs of the shape {0, 3}, {1, 2}, {8, 11}, {9, 10}, where it equals 2. Each of those four has Q = 0 and M = 1, so (U) asks for (Q²) = 3. The local part is under the budget by 1, and it is not over the budget anywhere else.

The same pair extends to all seven edges without breaking the cross identity. Index edges by ℤ/7ℤ. At edge i let μ fail to swap twins exactly on edges i+1 and i+2, wired by (i+1, b) ↔ (i+2, b), and let ν̃ fail to swap twins exactly on i−1 and i−2, wired by (i−1, b) ↔ (i−2, b). Every other edge is swapped as a twin. The resulting bit matrix a(i → j), with a dot on the diagonal, is

```
0  .001111
1  1.00111
2  11.0011
3  111.001
4  1111.00
5  01111.0
6  001111.
```

Each row and each column has exactly two zeros. The cross identity holds for all 14 × 12 ordered pairs: a bit read from μ at its tail equals the bit read from ν̃ at its head. Of the 21 unordered edge-pairs, 7 have both bits equal to 1 and 14 have exactly one. The 14 orbits over the double-1 pairs have Q = 2 on the mate. The other 28 orbits have Q = 1 on the mate and their entry 2 elsewhere. No row of the forced, edge-meeting part of Q has two 2's, a sum above 12, or a sum of squares above 14.

(Ue) on the two edges of such an orbit is exact: the known mass is already 2 and every orbit through that edge is known. On an edge v outside e(o) the right-hand side is 4, and the known mass is 0 or 1, with eight orbits still unknown. For the orbit of {0, 2}, over edges {0, 1}, the seven values are

| edge v | right-hand side | known mass | unknown orbits |
|---|---|---|---|
| 0 | 2 | 2 | 0 |
| 1 | 2 | 2 | 0 |
| 2 | 4 | 1 | 8 |
| 3 | 4 | 0 | 8 |
| 4 | 4 | 0 | 8 |
| 5 | 4 | 0 | 8 |
| 6 | 4 | 1 | 8 |

The slack is positive. Saturation, which is the step in `noTwin` that uses k = 14, needs mass k − 4 = 10 on C(5, 2) = 10 disjoint edge-pairs and at most one per pair. That needs Q = 2 on every mate, so that (Ue) pushes the whole remaining mass onto the disjoint pairs and (U) at a mate pair forbids using both orbits of any pair. Here 28 orbits have mate entry 1, and the mass off e(o) on a free row is 9 rather than 10. The parity step does not start.

The star maps already determine Q on the 441 edge-meeting pairs. Propagating symmetry, the row sum 12, uniqueness of the entry 2, (Ue), and (U) leaves every one of those values in place and does not assign any of the 420 disjoint pairs. The bounds do not go empty. The same propagation on the all-twin choice also leaves the 420 disjoint pairs unfixed. The contradiction in `noTwin` is a parity count on those pairs, and it needs every mate entry to be 2. This matrix does not have that. Two sign patterns on the same support, the parallel wiring above and the wiring (i+1, b) ↔ (i+2, 1−b), and the mixed choice with parallel μ and crossed ν̃, all survive the same propagation.

## A wiring the same count does kill

The count is not vacuous. Let μ = ν̃ at every edge, with zeros on the triangle of edges {0, 1, 2}: each of those edges wires the other two by (d1, b) ↔ (d2, b), and edges 3, 4, 5, 6 are pure twins. Row and column zero-counts are legal, and the cross identity holds. The orbit of {0, 2}, over {0, 1}, then has Q = 2 on both of the following orbits:

- the orbit of {0, 4}, over {0, 2}, because at point 0 the two maps agree and both send 2 to 4;
- the orbit of {2, 4}, over {1, 2}, because at point 2 the two maps agree and both send 0 to 4.

Those two entries already contribute 4 to the sum of squares and 4 to the row sum, so Σ(Q² − Q) ≥ 4. The diagonal of (U) at k = 14 gives Σ Q² = 14 and Σ Q = 12, hence Σ(Q² − Q) = 2, and an entry in {0, 1, 2} contributes to that difference only when it equals 2. Two entries equal to 2 make the row impossible. The same double partner appears for the 7-cycle support, zeros along {i, i+1}, with μ = ν̃ at every vertex, parallel or crossed.

This is ordinary partner uniqueness. The same difference Σ Q² − Σ Q = 2 holds for every strongly regular graph with these λ and μ, with k in place of 14, so Paley(9) and BvLS(243) obey it too. It removes some non-twin wirings. It does not remove the circulant, whose forced part has one 2 per row.

## What this does not show

The circulant is a system of star maps, plus the edge-meeting part of Q. It is not a quotient system. The 420 disjoint pairs were not assigned, and (S) was only checked as an interval large enough to contain the right-hand side. Nothing here produces a model of cases 1 or 0, and nothing here contradicts them.

`noTwin` still applies only when every partner is the mate. The configuration above has 28 orbits whose mate entry is 1. Conway/Z2QuotientMate.lean already records that a non-mate partner is not excluded by (U), (Ue), (S), and (So). This pass does not exclude it either.

Forcing the twin property would have deleted cases 1 and 0 at one stroke, the way `noTwin` deleted case 2. The k = 14 row arithmetic does not force it. There is no derivation of `NoInvolutionOneFixed`, and none of the nonexistence of a `QuotientSystem`, from the equations in Conway/Z2Quotient.lean.

## Status of hZ2

PENDING.

## Review (2026-10-22): the conclusion above is not supported, and the example is excluded

**Correction.** The sentence "It is not forced" at the top of this note claims more than the calculation shows. The calculation found a non-twin system of star maps that survives local bound propagation on the 441 edge-meeting orbit pairs. It never asked whether the 420 disjoint pairs and the signs can be completed, as the section "What this does not show" itself says. The correct statement is: *local propagation does not force the twin property.* Whether a full quotient system, or a residual, forces it is still open.

**The circulant example has no completion.** The star maps fix X on every pair of far vertices whose edge sets meet ({p, u} ~ {p, v} iff v = μ_p(u); {p, u} ~ {p′, w} iff w = t(ν̃_p(u))). `scripts/z2_starmap_probe.py` builds that partial X for the circulant of this note in the four wiring variants (μ and ν̃ each parallel or crossed). It checks that the two rules agree wherever both apply, that X is symmetric and flip-invariant, and that X(y, flip y) = 0. Each variant fixes 1806 entries of X and leaves the 1680 edge-disjoint entries free.

| test | base | result | status |
|---|---|---|---|
| quotient CNF + 924 units on P, B, s | `scripts/z2_quotient_cnf.py` (Python) | all 4 variants `s UNSATISFIABLE`, CaDiCaL and Kissat, 3-7 s, 108-1077 conflicts | EXPLORED |
| residual CNF + 1806 x-units | Lean export `Z2_case2.cnf` (sha256 d8a7edf6…, `lake exe z2cnf`), with its two partner units (lines 448184-448185: x(0,1), x(0,12)) removed | all 4 variants `s UNSATISFIABLE`, 32-141 conflicts; drat-trim `s VERIFIED`, cores 476 / 476 / 682 / 762 clauses | PROVED at CNF scope |

Removing clauses keeps `cnfZ2_sound` valid, so every flip-invariant Conway residual satisfies the base clauses. The four certified refutations therefore say that no flip-invariant Conway residual has the X values of any of the four circulant variants on the edge-meeting pairs. This excludes the example of this note. It does not show that the twin property is forced, and it does not delete case 1 or case 0. Files: omarchy `~/conway_kit/z2_starmap_20261022/` (`status.log`, `status_resid.log`, `provenance.txt`, cores `core_par_par.cnf`, `core_par_cross.cnf`).

**Locality.** On the same residual base, fixing the circulant's star maps only at the points of edge 0, or of edges 0 and 1, ended `s UNKNOWN` at 600 s (about 130000 conflicts). Fixing them on edges 0, 1 and 2 (810 x-units) gave `s UNSATISFIABLE` in 95-110 conflicts (EXPLORED, no DRAT). Once the star maps are fixed the completion is easy for a solver, so the difficulty of the full problem lies in choosing the star maps.

**Random star maps.** `scripts/z2_starmap_random.py` (seed 20261022) drew valid star-map data on edges 0, 1, 2: involutions, t-conjugation, cross identity, agreeing rules. The runs used the same residual base with a 300 s cap and no DRAT (EXPLORED):

| draw | non-twin map values | result |
|---|---|---|
| twin on edges 0, 1, 2 | 0 | `s UNSATISFIABLE`, 37656 conflicts |
| one defect from twin, 3 draws | 8 | `s UNSATISFIABLE`, 10444-15101 conflicts |
| random, 12 draws | 68-72 | 1 `s UNSATISFIABLE` at the root, 11 `s UNKNOWN` (45215-81160 conflicts) |

Configurations near twin die quickly. Random configurations far from twin are not decided in 300 s. This is not evidence that the twin property is forced. It points to a different, local statement: twin star maps on three edges, not on all of them, may already be impossible. `noTwin` needs every partner to be the mate. A DRAT-certified test of twin maps on 1, 2 and 3 edges, and of the defect draws, was run under `~/conway_kit/z2_starmap_20261022/twin/`. See "Local twin test, results" below.

Status of path 1: the twin question is **PENDING**. The note's example is excluded at CNF scope.

### Local twin test, results (2026-10-22)

Base: the Lean residual `Z2_case2.cnf`, partner units removed, plus x-units fixing twin star maps (μ = ν̃ = t) at the points of the listed edges. Everything else is free. CaDiCaL 2.1.3 with DRAT, 3600 s cap, then drat-trim. Run directory: `~/conway_kit/z2_starmap_20261022/twin/` (`status_twin.log`).

| twin star maps fixed on | x-units | result | conflicts | drat-trim | status |
|---|---|---|---|---|---|
| edges 0, 1, 2 | 810 | `s UNSATISFIABLE` | 37656 | `s VERIFIED`, core 90395 | PROVED at CNF scope |
| edges 0, 1 | 546 | `s UNSATISFIABLE` | 165738 | `s VERIFIED`, core 201688 | PROVED at CNF scope |
| edge 0 | 276 | `s UNKNOWN` (timeout) | 823901 | none | EXPLORED |
| one defect from twin on edges 0, 1, 2 (3 draws, two identical) | 810 | `s UNSATISFIABLE` | 10444-15101 | `s VERIFIED`, cores 35438 / 51957 | PROVED at CNF scope |

Meaning, within the CNF scope: no flip-invariant Conway residual has twin star maps at all four points of two matching edges. With `cnfZ2_sound` (the base clauses are a subset of a sound CNF), this is a statement about every involution of a Conway graph that fixes one vertex. It is much weaker than hZ2: it does not delete case 1 or case 0, because a configuration can have at most one twin edge.

Two cautions:
- **It is specific to k = 14.** This corrects an earlier line of this note. BvLS(243) has 11 twin edges per involution and Paley(9) has 2, so two twin edges do occur at other k. The non-twin controls Γ₃ and Γ₄ (docs/hz2_paths/08_literature.md) have exactly 1. Every control involution (363 in all) has either 1 or m twin edges. At k = 14 the CNF result above, together with `noTwin`, matches the half "two twin edges force all twin edges" of that pattern. No hand proof of either half exists.
- **The cores are large** (90k and 202k clauses) and grow as the hypothesis weakens. A Lean proof will not come from reading the core. It needs a hand argument.

Status of the twin question: PENDING. Twin star maps on a single edge are undecided at k = 14 (one hour, about 824000 conflicts). They do occur at k = 22.

### Twin-edge count split, results (2026-10-22)

The results above leave twin edge counts 0 and 1. The count split tests both on the same base: `Z2_case2.cnf` with the two partner units removed (lines 448184-448185), which is the unnormalized residual CNF. "Edge i is twin" means the 24 literals X({p,u},{p,u'}) = 1 and X({p,u},{p',u}) = 1 for p on edge i.

- T0: 7 clauses, one per edge. Each is the disjunction of the 24 negated literals, so no edge is twin.
- T1: the 24 units for edge 0 twin, plus the T0 clauses for edges 1-6. Choosing edge 0 loses nothing, because the base CNF is invariant under relabelling the matching.

CaDiCaL 2.1.3, no DRAT, cap 14400 s, nice 10. Run directory: `~/conway_kit/z2_starmap_20261022/tcount/` (`status_tcount.log`).

| run | result | conflicts | status |
|---|---|---|---|
| T0 (no twin edge) | killed at 14400 s (rc=124), no `s` line | 12539323 | EXPLORED |
| T1 (exactly edge 0 twin) | killed at 14400 s (rc=124), no `s` line | 22467752 | EXPLORED |

Both runs timed out, so neither count is excluded. If both were refuted with DRAT, then with the two-edge result above and `cnfZ2_sound` every count of twin edges would be excluded, and hZ2 would hold at CNF scope. That is still open. At 4 h neither added constraint was enough: T0 adds only seven long clauses, and T1's 24 extra units were not enough either. A rerun with a longer cap or with a cube split on edge 1 would be a guess, not a plan.

Status: PENDING.
