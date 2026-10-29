# Path 21. Routes to close hZ2 after Theorem P′, independent of Djematene

Date: 2026-10-28. hZ2: **PENDING**. Companion to docs/audit_2026-10-28.md (main checkout). Nothing here is a proof. No SAT solver ran. Nothing was committed.

Constraint added by the user on 2026-10-28: hZ2 is his TFG, and the proof must be completely different from Djematene's order-2 draft (Dj2, 08_literature.md). Dj2 works with the signed quotient on the 49 odd orbits, a rank-22 tight frame, det N a power of 7, and an embedding into one of Borcherds' 156 odd unimodular rank-24 lattices, closed by an uncertified search. Routes based on the 7-adic or discriminant structure of the odd eigenlattice of N = M_odd + 4I (N² = 7N, rank 27) overlap Dj2 §3, so they are left out below. The order-3 part of the classification (`conway_no_z3_fpf`, `conway_no_z3_fixed3`) formalizes Djematene's order-3 preprint. A TFG has to credit that.

## Starting point

- `noInvolution_iff_kdeg2` (PROVED (choice-free), [propext, Quot.sound]): hZ2 iff no flip84-invariant Conway residual has a kind-2 graph K of maximum degree ≤ 2. That leaves 29 isomorphism types, and 15,796 labelled graphs on the 7 matching edges (count checked by enumeration).
- Even-quotient cubes (Python `qcnf.py even` + 21 kind-2 units, no Lean bridge):
  - certified on two machines: 76, 282, 918;
  - certified on omarchy only: 278, 989;
  - closed by pysat without DRAT (EXPLORED): 14 types;
  - no verdict: 0, 897, 899, 951, 985, 1002, 1004, 1007, 1008, 1009.
- The quotient-run logs in Zenodo D (`q0/q1/qall_even`, `q*_full`, `T0/T1`) contain no `s` line. They were interrupted, so they are EXPLORED.

## (a) Lean bridge for the even-quotient encoding

What exists: the uncommitted `Conway/Z2CnfQuotient.lean` and `cnfEvenQuotient_sound` ([propext, Quot.sound]). Its CNF is `p cnf 758982 2955834`. The Python CNF is `p cnf 168315 1004199`, so no existing DRAT proof applies to it.

Work needed:
1. Port `qcnf.py even` to Lean clause for clause: pairwise exactly-one, the recursive totalizer `counter`, `and_`, and the guarded `equals`, with the same variable order. Prove soundness by giving the totalizer outputs the value [count ≥ j]. Acceptance test: sha256 equals `ca62e390…` (qall_even.cnf). Estimate: 3 to 5 days.
2. Prove that `QuotientSystem` is invariant under 2^7⋊S7. The Python `group_check` gives the transformation rules: σ on orbits, signs ε. Estimate: 2 to 4 days.
3. Give a canonical form for K: for each of the 15,796 labelled graphs, a witness relabelling to one of the 29 representatives, checked by `decide +kernel` in chunks. The obstacle is enumerating the 2^21 subsets in the kernel. A constructive canonical form (sort components by type) avoids that and is harder to write. Estimate: 3 to 7 days.
4. Bridge Theorem P′ to the quotient level. K is read off `Q X` by definition, so this should be short.

If it succeeds: hZ2 follows from 29 even-quotient refutations. Five certificates exist (three of them only on omarchy). The 14 pysat closures need DRAT reruns. Ten types have no verdict.

Risk: the even quotient is a relaxation. Theorem P needs (S)/(So) (11_sparse_cubes.md), so the even quotient may be satisfiable for K = ∅ or for other low-K types. In that case this route cannot close hZ2 alone. Cube 0 has run 49 h on ParaFROST without a verdict, which is consistent with that.

## (b) K-type split of the Lean residual CNF, with (S) and symmetry breaking

The residual CNF `cnfZ2bc` (963,144 vars, cuts of note 15) contains (S). The K-type of a residual is a set of literal conditions on primary variables, via `Cuts.k2_iff`:
- c ∈ K: two positive units;
- c ∉ K: one binary clause.

Work needed:
- The existing normal form (three_cases / level2: the partner of the far vertex {0,2}) uses the full group 2^7⋊S7. It has to be replaced by "K canonical first, then the partner normalized under Stab(K)". That takes new kernel tables per type. For K = ∅, Stab(K) is the whole group, so the existing case-1/0 CNFs plus 21 binary clauses are already a valid split.
- `Z2Cases.relabel` exists, so the residual-level invariance is already proved.

Estimate: 1 to 2 weeks of Lean, plus solver time.

This is not plain CDCL on cut10. The cut10 runs (all rc = 124) had no K-type units and no symmetry breaking under Stab(K).

Cheapest test (needs omarchy and your SAT authorization): on the certified cubes 76, 282, 918, compare the even quotient with the full quotient (`qcnf.py full`) + kc units. If (S) makes them much faster, (b) and a full-quotient version of (a) are worth building. If not, the low-K types need mathematics.

## (c) New mathematics without lattices

The line of this project is the parity counts of Theorem P (11) and Theorem P′ (14). They use k = 14 visibly (S1: 2(2m−4) = (m−2)(m−3) only for m = 7) and have no counterpart in Dj2. Next targets, in order:

1. **No edge of K-degree 2.** Note 14 §5 found that, at a degree-2 edge, f mod 2 is not determined on the patterns with c_r ∈ {0, 2}. The missing count has to come from the far–far adjacency A_W. Note 14 §7(a) derived by hand that the six letter classes at a kind-2 edge-pair {0, s} give an equitable partition of A_W; the controls cannot test this, because S1 fails at k = 22.
   - Plan: add the A_W letter-class rows (INT restricted to the classes, LINE and TW of 14 §6) to the full one-point system of `q0_onepoint_deg2.py`. Then search for a GF(2) or integer certificate, the same way Theorem P was found.
   - If found, K becomes a matching: types ∅, P2, 2P2, 3P2 (cubes 0, 1009, 1002, 897), a new Lean theorem of the same kind as P′.
   - Screens: every k-general row on the 363 controls. Every k = 14 row must fail on the m = 11 controls.
2. **K a matching, edge of K-degree 1.** Only one S1 holds per such edge. A count with two anchors, one on each end of a kind-2 edge-pair, has two S1 inputs sharing one edge-pair. That has not been tried: note 19 used anchors 0, 2, 4 on a degree-2 edge.
3. **K = ∅.** No S1 at all. Note 20 shows that (U)/(S) alone do not refute it. Any argument there must use the vertex level (star maps, A_W). This is the hardest case and the one most likely to need a certified computation in the end.

Cost: open-ended, measured in weeks. Each step that works is a new theorem with a short Lean proof, as P and P′ were.

## (d) Other

- **A global parity count.** Sum the Theorem P count over all 14 anchor points instead of one anchor. Defect terms that are uncontrolled at one anchor may cancel in pairs (each far orbit is counted from both ends of its base). Not tried. Cheap to test on the controls, since the k-general part must hold at m = 11.
- **Literature specific to involutions of srg(99,14,1,2).** Makhnev 1988 (*) and Makhnev 2010 Cor. 2.4 (not inspected) are in 08. No source other than Dj2 claims hZ2.

## Ranking for a TFG with new results

1. **(c)1 + (d) global count** (mathematics, new theorems, short Lean proofs). First step: build the one-point system with the A_W letter-class rows at a degree-2 edge, screen it on the 363 controls, and look for a GF(2) certificate. No solver needed.
2. **(b)** (residual CNF with (S), K-type split, Lean bridge). First step: the 76/282/918 even-vs-full comparison on omarchy.
3. **(a)** (makes the existing certificates count). First step: port `qcnf.py even` to Lean and match the sha256 `ca62e390…`. No solver needed.
