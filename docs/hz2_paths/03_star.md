# Star complements of Q for eigenvalue 3

Direction 3 of the hZ2 quotient. The calculation does not refute `QuotientSystem` and does not prove `NoInvolutionOneFixed`. It does not delete case 1 or case 0. hZ2 stays PENDING.

No solver was run. No Lean build was run. The enumeration of complements was not started.

## What the direction asked

`docs/hZ2_block_analysis.md` §4 assigns Q the eigenvalues 12, −2, 3, −4 with multiplicities 1, 6, 20, 15. A real symmetric matrix of order 42 with an eigenvalue of multiplicity 20 has a star complement of order 22. The Cvetković–Rowlinson reconstruction lists the graphs with a given star complement by inner products against `(μI − A_H)^{-1}`. Q has entries in {0, 1, 2}, and equation (U) has the explicit design term `Mq`. The textbook listing does not apply unchanged.

The question is whether the identity adapts, and whether a 22-vertex search is smaller than the open SAT on the twelve subcases `Z2_c1_s{3,4,24,25,26,44,60}` and `Z2_c0_s{2,6,45,46,72}`.

## The matrix W is design data

`quotient_U` is PROVED (choice-free). For a quotient system it says

`Q² + Q + Mq = 12 I + 4 J`.

Rearrangement gives

`(Q − 3I)(Q + 4I) = 4J − Mq`.

Write `W` for the right-hand side. `Mq o o' = |e(o) ∩ e(o')|` depends only on the 42 orbits. `W` is known before `Q` is known. Since `W` is a polynomial in `Q`, any quotient matrix preserves the eigenspaces of `W`.

`Q_symm` gives symmetry, so `Q` is diagonalizable over the reals. On a `W`-eigenvector with eigenvalue `μ`, every eigenvalue `λ` of `Q` satisfies `(λ − 3)(λ + 4) = μ`. The integer roots are already in `Conway/Z2QuotientEven.lean`:

| equation | roots, from `quad_156`, `quad_2`, `quad_12` |
|---|---|
| `λ² + λ = 156` | 12 or −13 |
| `λ² + λ = 2` | 1 or −2 |
| `λ² + λ = 12` | 3 or −4 |

## Spectrum of Mq, as a calculation

`Conway/Z2QuotientEven.lean` exhibits 42 vectors and proves they are eigenvectors of `Mq`: `ones` with eigenvalue 24, each `h i` with eigenvalue 10, fourteen symmetric `ker` vectors with eigenvalue 0, and twenty-one alternating `alt` vectors with eigenvalue 0. The same file records that linear independence is not a theorem. `sym_inv_check` is a mod-11 inverse of the 21 symmetric columns on one representative per edge-pair. The descent from that inverse to a basis of `R^42` is not written. `hand_split_not_proved` says the hand multiplicities are not claimed.

The missing independence was checked here by integer row reduction, outside Lean. The matrix with those 42 columns, built from `repTab` and the same formulas as `Z2QuotientEven`, has rank 42 modulo 11, 13, 17, and 101. A vanishing determinant would vanish modulo every prime. The columns are linearly independent over `Q`. Status of this rank check: EXPLORED. It is a deterministic modular calculation, not a kernel proof.

The seven vectors `h i` have rank 6 modulo 11, and `sum_i h i = 0`. With the basis above, the spectrum of `Mq` is `24^1`, `10^6`, `0^35`. The spectrum of `W = 4J − Mq` on the same basis is

`144` on `span{ones}`, `−10` on `span{h i}`, `0` on the 35-dimensional kernel.

`q_on_ones` puts eigenvalue 12 on `ones`, so the line is not the root −13. The six vectors `e_i − e_6` are −2 eigenvectors by `q_on_diff`, and `diff_independent` says they are independent. They lie in `span{h i}` because `h i = 7 e_i − 2·ones` and `sum_i h i = 0`, so `e_i − e_6 = (h i − h_6)/7`. Six independent vectors fill a 6-dimensional space. The root 1 does not occur.

The remaining 35 dimensions carry eigenvalues 3 and −4 only. The diagonal of `Q` is 0, so the trace is 0. With the 12 and the six −2's already placed,

`12 + 6·(−2) + 3b − 4(35 − b) = 0`

forces `b = 20` and `35 − b = 15`. This is the same numerical constraint as `trace_split_unique`, now with the eigenbasis identified by the rank check. It is the hand spectrum of §4.

This is not an obstruction. `docs/hZ2_quotient.md` already records that the multiplicities do not refute a quotient system. Every quotient system has this spectrum once the basis is granted, including any system that cases 1 and 0 might still have. Paley(9) and BvLS(243) are all-twin and use a different degree in place of `k = 14`. They have different spectra. They neither confirm nor kill a statement about these multiplicities. The arithmetic uses `k = 14` through the row sum 12 and through `(Ue)`, which supplies the −2 eigenvectors. Using `k = 14` is necessary and still not sufficient. A spectrum the twelve subcases satisfy is the kind of result the path was told not to count.

## The free data is a 20-plane

Grant the basis. Let `P_ones` and `P_H` be the orthogonal projections onto `span{ones}` and `span{h i}`. Let `K = ker Mq`, of dimension 35, and let `Π` be the orthogonal projection onto a 20-dimensional subspace `E ⊂ K`. The matrix

`Q = −4 I + 16 P_ones + 2 P_H + 7 Π`

is symmetric, preserves the three spaces, and satisfies `(Q − 3I)(Q + 4I) = W`. The checks on each space are scalar: `−4 + 16 = 12` on `ones`, `−4 + 2 = −2` on `H`, `−4 + 7 = 3` on `E`, and `−4` on `K ∩ E^⊥`.

`P_ones` has every entry `1/42`. `P_H` was computed from the Gram matrix of `h 0, …, h 5`, which is `490 I − 70 J` on those six vectors. Its entries depend only on the relation of the two orbits:

| relation | `P_H` |
|---|---|
| diagonal | `1/7` |
| mate, same two edges | `1/7` |
| `Mq = 1` | `3/70` |
| `Mq = 0` | `−2/35` |

The trace is `42 · (1/7) = 6`, and each row sums to 0. Both match the rank and the orthogonality to `ones`.

The zero diagonal of `Q` then forces every diagonal entry of `Π` to be `10/21`. The trace of `Π` is `42 · (10/21) = 20`, so the diagonal constraint matches the rank and does not cut the dimension. Off the diagonal, `Q o o' ∈ {0, 1, 2}` forces `Π o o'` to be one of three rationals:

| relation | `Q = 0` | `Q = 1` | `Q = 2` |
|---|---|---|---|
| mate | `−2/21` | `1/21` | `4/21` |
| `Mq = 1` | `−1/15` | `8/105` | `23/105` |
| `Mq = 0` | `−4/105` | `11/105` | `26/105` |

An admissible `Q` is exactly a choice of these values such that `Π` is an orthogonal projection of rank 20 onto a subspace of `K`, each row has a single entry 2, `(Ue)` holds, and the 1-entries admit a signing `S` with `(S)` and `(So)`. That is `QuotientSystem` written in the eigenbasis of `Mq`. The 2-adic genus, the 7-adic genus, oddity, frame traces, and the mod-7 rank were already tried on this matrix and do not refute it. They were not reopened.

## The reconstruction identity does adapt

Assume the multiplicity 20 from the calculation above. Let `C` be a set of 22 orbits such that the principal submatrix `A = Q_C` does not have 3 as an eigenvalue. Let `B` be the 22 × 20 block of entries between `C` and its complement `X`, and let `D` be the principal block on `X`. Symmetry and `dim ker(Q − 3I) = 20` are equivalent to the Schur identity

`B^T (3I − A)^{−1} B = 3I − D`.

The diagonal of `D` is 0, so each column `b` of `B` satisfies `b^T (3I − A)^{−1} b = 3`. Two columns satisfy

`b_u^T (3I − A)^{−1} b_v = −Q(u, v) ∈ {0, −1, −2}`.

For a simple graph the same identity says that the columns lie in `{0, 1}^t` and the inner products lie in `{0, −1}`. Both restrictions fail here. Columns lie in `{0, 1, 2}^22`, and a partner entry contributes the third value −2. The algebraic identity needs only symmetry and the eigenvalue, so that part adapts. The enumeration procedure does not. It branches on a yes-or-no adjacency, and there is nothing to branch on until the three-valued entries and the partner matching are put back in.

`W` is not scalar. A star complement is a labeled 22-subset of the fixed 42 orbits. The restriction of `Mq` to that subset sits in (U). There is no list of abstract graphs on 22 vertices that every such `Q` must induce.

The image of `Q − 3I` is `span{ones} ⊕ span{h i} ⊕ (K ∩ E^⊥)`, of dimension `1 + 6 + 15 = 22`, because

`Q − 3I = 9 P_ones − 5 P_H − 7 proj_{K ∩ E^⊥}`.

A 22-set `C` is a star complement for that plane when the coordinate projection of this image onto `C` is injective, equivalently when `det(A − 3I) ≠ 0`. The plane `E` is the unknown. Different planes have different separating sets. The equations that define the complements are the equations for `Π` in the previous section, together with this determinant condition. They still quantify over the 20-plane. They are not a finite list written down in advance of `Q`.

## The search is larger than the open SAT

The open SAT is the twelve residual CNFs, each with 963144 variables and 1897814 clauses. Cube 37 of each level-2 split, and cube 1297 of each level-3 split, are PROVED at CNF scope. The other leaves are PENDING. Level 3 has 15564 unresolved cubes. Nothing in a star-complement count removes one of those CNFs.

The object a complement search would actually build is a quotient system. `scripts/z2_quotient_cnf.py` encodes that system with three variables `P`, `B`, `s` on each unordered pair, so `3 · C(42, 2) = 2583` base variables. The totalizers in `encode` add further variables. Counting from the recurrence in that function, without writing a CNF and without calling a solver, gives 296184 auxiliary variables in the (U) and (S) block and 22050 in the (Ue) and (So) block. The instance is on the order of `3.2 · 10^5` variables, one formula.

A star-complement search does not start from a known block `H`. It starts by choosing the 22-set. There are `C(42, 22) = 513791607420` labeled sets. The matching-preserving group used in `z2_quotient_cnf.py` has order `2^7 · 7! = 645120`. Orbit counting was not run. Division by the group order only gives a lower bound: at least 796428 orbits of 22-sets. For one fixed labeled block, the columns in `{0, 1, 2}^22` with sum at most 12 and at most one entry 2 already number 26165186, before the inner-product test against `(3I − A)^{−1}` and before the partner, `(Ue)`, and the signing.

The vertex count 22 is smaller than 42 and smaller than 84. The search is not. The first stage, the choice of the 22-set, is already larger than the quotient formula, and the quotient formula is the smaller encoding of the same decision.

## What a later run would return

If a later enumeration met every admissible 22-set and every extension, and found nothing, that empty list would refute `QuotientSystem`. `noInvolution_of_noQuotient` would then give the body of `NoInvolutionOneFixed`. If it found an extension that also carries a signing `S` with (S) and (So), the find would be a quotient system. The converse of `quotient_forward` is not proved, so the find would not be a residual and would not be a Conway graph.

Those are the two outcomes of the quotient CNF. The star-complement identity is a change of branching order on that same system. It does not add a constraint past (U), (Ue), (S), and (So). It does not delete case 1 or case 0.

`noTwin` deleted every all-twin residual by a counting contradiction that uses the row sum 12. The star-complement calculation recovers the multiplicity §4 already stated, and a reconstruction identity that holds for any real symmetric matrix with that multiplicity. The twelve subcases are untouched.

## Status

hZ2 is PENDING.

## Decision (2026-10-22): not pursued

The star-complement search is closed as a route. Reasons:

- The enumeration does not adapt. The reconstruction identity needs only symmetry and the multiplicity, but the listing step branches on 0/1 adjacency. Q has entries in {0, 1, 2}, a partner matching, and the fixed term `Mq`. There is no finite list of 22-vertex complements that is independent of the unknown 20-plane `E`.
- The search is larger than the problem it would replace. Choosing the 22-set alone gives at least 796428 orbits under the matching-preserving group, and each labeled block allows 26165186 candidate columns before any test. The quotient CNF (`scripts/z2_quotient_cnf.py`, about 3.3 · 10^5 variables) encodes the same decision more compactly, and it already timed out at 2 h at levels 0, 1 and 2 on omarchy (EXPLORED).
- It adds no constraint beyond (U), (Ue), (S), (So). It changes the branching order, not the system, and deletes neither case 1 nor case 0.

Kept for other paths: the parametrization Q = −4 I + 16 P_ones + 2 P_H + 7 Π, with Π a rank-20 projection inside `ker Mq`, diagonal 10/21 and nine admissible off-diagonal values (table above). It turns a quotient system into 42 vectors in R^20 with a prescribed finite set of Gram values. Paths 2 (local census) and 5 (Krein-type positivity) should use it: positive semidefiniteness of principal blocks of Π and of the complementary projection on `ker Mq` is a k = 14-specific constraint that the failed attacks did not test. The modular rank check (rank 42 modulo 11, 13, 17, 101) would also close the gap recorded by `hand_split_not_proved` in `Conway/Z2QuotientEven.lean`. That is a small Lean lemma of low priority, because multiplicities do not refute a quotient system.
