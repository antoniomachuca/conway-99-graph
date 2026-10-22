# Krein positivity on the split eigenspaces

Status of this note: **EXPLORED**. The arithmetic below was checked with exact rational arithmetic and with integer matrix products. It is not a Lean proof. hZ2 stays **PENDING**. The calculation does not produce `NoInvolutionOneFixed`, and it does not produce the nonexistence of a `QuotientSystem`.

Scope: the 42-orbit quotient of a flip84-invariant residual, equations (U), (Ue), (S), (So) as in `Conway/Z2Quotient.lean` and docs/hZ2_quotient.md. The open remainder after `noTwin` is cases 1 and 0. Paley(9) and BvLS(243) are all-twin, so they are used only as the parameter values k = 4 and k = 22 of the same formal identities. They do not certify a statement about cases 1 and 0.

## What was tested

(U) gives Q² explicitly, and (Ue) gives the mixed product QM. Every polynomial in Q therefore reduces to a linear combination of I, J, Q and M, where M is the fixed edge-intersection matrix M(o, o') = |e(o) ∩ e(o')|. The same reduction for Σ, using Σ² = (k − 2)I − Σ − G, writes the spectral idempotents of Σ as linear combinations of I, Σ and G. Their entries depend on the pair type. The test is whether those Gram matrices, and the Hadamard products of distinct idempotents, have nonnegative principal minors at k = 14.

A minor that is negative for one filling and nonnegative for another does not exclude a quotient. An exclusion would be one minor that is negative for every filling of the free entries allowed by the row sums.

## The matrices that do not depend on Q

There are m = k/2 matching edges and n = m(m − 1) orbits. Two orbits lie over the same edge-pair or over distinct edge-pairs. Direct expansion on that indexing gives the integer identity

M(M − 2(m − 2)I) = 8J.

It was checked by an integer product on the 42 × 42 matrix at m = 7 and on the 110 × 110 matrix at m = 11. The eigenvalues are then 4(m − 1) once, 2(m − 2) with multiplicity m − 1, and 0 with multiplicity m(m − 2). At k = 14 this is 24¹, 10⁶, 0³⁵. The trace is 2n, which matches.

(Ue) is Σ_w E_v(w) Q(o, w) = 4 − 2 E_v(o). Contracting with the definition of M gives

(QM)(o, o') = 8 − 2 M(o, o').

Q and M are symmetric, so they commute. On each eigenspace of M, (U) becomes a quadratic. With the all-ones eigenvalue k − 2 and trace 0, the only solution in range at k = 14 is

Q: 12¹, (−2)⁶, 3²⁰, (−4)¹⁵.

The same trace count for Σ, which is symmetric and satisfies (S − 3I)(S + 4I) = −G with a 7-dimensional kernel of eigenvalue 0, forces

Σ: 0⁷, 3²⁰, (−4)¹⁵.

Both splits are the hand spectra of docs/hZ2_block_analysis.md §4. `Conway/Z2QuotientEven.lean` records that the passage from the polynomial of M to a basis is not written in Lean. The minor test below is conditional on these eigenvalues. At k = 22 the analogous trace equation for Q has four solutions. The control realises the solution with no eigenvalue 1, namely 20¹, (−2)¹⁰, 4⁵⁵, (−5)⁴⁴, and that is the split used for the comparison.

## Idempotent entries

Write E = a I + b J + c Q + d M, and read (a, b, c, d) off the four joint eigenspaces. At k = 14:

| idempotent | eigenvalue | multiplicity | (a, b, c, d) | diagonal |
|---|---|---|---|---|
| E₁₂ | 12 | 1 | (0, 1/42, 0, 0) | 1/42 |
| E₋₂ | −2 | 6 | (0, −2/35, 0, 1/10) | 1/7 |
| E₃ | 3 | 20 | (4/7, −4/105, 1/7, −1/35) | 10/21 |
| E₋₄ | −4 | 15 | (3/7, 1/14, −1/7, −1/14) | 5/14 |

The diagonal equals multiplicity over 42 in each row. Off a diagonal entry the value is b + c Q + d M. The nine pair types (Q, M) ∈ {0, 1, 2}² give

| (Q, M) | E₃ | E₋₄ |
|---|---|---|
| (0, 0) | −4/105 | 1/14 |
| (0, 1) | −1/15 | 0 |
| (0, 2) | −2/21 | −1/14 |
| (1, 0) | 11/105 | −1/14 |
| (1, 1) | 8/105 | −1/7 |
| (1, 2) | 1/21 | −3/14 |
| (2, 0) | 26/105 | −3/14 |
| (2, 1) | 23/105 | −2/7 |
| (2, 2) | 4/21 | −5/14 |

E₋₂ depends only on M: −2/35 + M/10. It equals the diagonal 1/7 on a mate pair, where M = 2. E₁₂ is the constant 1/42.

For Σ, F = α I + β Σ + γ G. At k = 14, G has off-diagonal values in {−1, 0, 1} for the standard representatives, diagonal 2, and F₀ = G/12. The other two are

F₃ = (4/7) I + (1/7) Σ − (1/21) G, diagonal 10/21,

F₋₄ = (3/7) I − (1/7) Σ − (1/28) G, diagonal 5/14.

## Two by two minors

A 2 × 2 principal minor of an idempotent is nonnegative exactly when the absolute value of the off-diagonal entry is at most the diagonal. At k = 14 every pair type satisfies this. The largest ratios |off| / diagonal are

| idempotent | k = 14 | k = 22 |
|---|---|---|
| E₃ | 13/25 at (Q, M) = (2, 0) | 11/27 at (2, 0) |
| E₋₄ | 1 at (2, 2) | 2/3 at (2, 2) |
| F₃ | 2/5 | 5/18 |
| F₋₄ | 1/2 | 1/3 |

Equality for E₋₄ at (Q, M) = (2, 2) is the twin-partner pair: the 2 × 2 is (5/14) times [[1, −1], [−1, 1]], with eigenvalues 0 and 5/7. It is positive semidefinite. At k = 22 the same pair type is definite. At k = 4 there are only two orbits, the quotient is the matrix with off-diagonal entry 2, and both idempotents are rank-one projectors.

Hadamard products of idempotents inherit the 2 × 2 bound from the factors, because each factor already satisfies |off| ≤ diagonal. The ambient strongly regular parameters were checked the same way. The eigenvalues of E_r ∘ E_r, E_s ∘ E_s and E_r ∘ E_s are nonnegative for (99, 14, 1, 2), for Paley(9), and for BvLS(243). That is the ordinary Krein condition on the 99-point parameters. It is already known to hold, and it does not see the quotient.

## Edge stars

Fix a matching edge. The 12 orbits through it form a set S on which (Ue) forces every row of Q to sum to 2. Inside S one has M = J + I + P, where P is the mate permutation. For any symmetric nonnegative matrix with those row sums, the operator norm is at most 2, and P contributes at most the squared norm. Substituting the coefficients of E₋₄ gives, for every vector v,

vᵀ E₋₄[S] v ≥ 0.

The same decomposition v = c · 1 + w with 1 orthogonal to w gives

vᵀ E₃[S] v ≥ (8/35) ‖w‖² ≥ 0.

So every principal submatrix of E₃ and of E₋₄ on an edge star is positive semidefinite for every filling consistent with (Ue). A sample 2-factor on the star at k = 22 has the same sign. This family of minors does not exclude a quotient.

## A negative minor at one filling

The ratio 1 for E₋₄ on a twin-partner pair is special to k = 14. It produces a negative 4 × 4 when two such pairs lie on disjoint edge-pairs and the ones are arranged in parallel.

Let A, A′ be mates and partners, so Q(A, A′) = 2 and M(A, A′) = 2, and let B, B′ be a second such pair on a disjoint edge-pair. (U) at a twin-partner pair forces the two rows to have disjoint supports. At k = 14 each of those rows has its ten ones on the 20 orbits of M = 0, and 10 + 10 = 20, so the supports partition that set. The only fillings of the four cross entries are the four patterns in which each of B and B′ is adjacent, in the Q = 1 sense, to exactly one of A and A′.

Two of the four patterns are crossed: A meets B and A′ meets B′, or A meets B′ and A′ meets B. For both, the 4 × 4 principal submatrices of E₃, E₋₂, E₋₄ and of every Hadamard product among them are positive semidefinite. The eigenvalues of the E₋₄ block are 0, 0, 4/7, 6/7.

The other two patterns are parallel: one of A, A′ meets both of B, B′, and the other meets neither. For Q(A, B) = Q(A, B′) = 0 and Q(A′, B) = Q(A′, B′) = 1, the E₋₄ block is N/14 with

N = [[5, −5, 1, 1], [−5, 5, −1, −1], [1, −1, 5, −5], [1, −1, −5, 5]].

The vector v = (−1, 0, 3, 3) satisfies vᵀ N v = −7, so vᵀ E₋₄ v = −1/2. The Rayleigh quotient is −1/38. The same block at k = 22, with the BvLS split, has least eigenvalue 184/32805 > 0 on this pattern, and all four patterns are positive semidefinite there. The configuration uses four orbits, so it does not exist at k = 4.

The parallel filling is therefore impossible at k = 14, while the crossed filling of the same four orbits passes every minor that was computed. A quotient can avoid the parallel filling. It can also have no twin-partner row at all. Cases 1 and 0 are the residuals in which the normalised partner of {0, 2} is not the mate. Nothing in the row sums forces them to contain a parallel pair of twin-partner rows.

## Screen of small sets

Up to the action that preserves M and G, there are 4 geometric types of 2 orbits, 18 types of 3 orbits, and 106 types of 4 orbits. Each type was filled with symmetric Q entries in {0, 1, 2} obeying three local consequences of the row sums: at most one 2 at each vertex, a 2 inside the set accompanied by no further positive entry of that vertex inside the set, and the (U) bound that products through the other vertices of the set do not exceed 4 − Q − M. At k = 14 the counts are

| size | fillings | fillings with a negative eigenvalue | types in which every filling fails |
|---|---|---|---|
| 2 | 12 | 0 | 0 |
| 3 | 198 | 1 | 0 |
| 4 | 8288 | 381 | 0 |

The single negative 3-point filling is a twin-partner pair plus a disjoint orbit with both cross entries 0. The partition count above forbids that filling: exactly one of the two cross entries is 1. Both of the surviving cross entries give a positive semidefinite 3 × 3, with determinant 0. The 381 negative 4-point fillings include the parallel pattern and many fillings that put a 2 next to zeros. Every one of the 106 types still has at least one filling in which E₃, E₋₂, E₋₄ and their Hadamard products are all positive semidefinite.

The same screen for the idempotents of Σ, with every signing of the Q = 1 pairs, covers sizes 2 and 3. No type fails for every signing. The least eigenvalue found is 0, from F₀ = G/12. At k = 22 the screen through size 3 found no negative filling.

The local rule that a 2 clears every other positive entry inside the set is stronger than the global row sum. The ten ones of a twin-partner row are allowed outside an edge star. Any filling that passed under the stronger rule remains admissible under the real row sum. The absence of a universally negative type is therefore not an artefact of that rule.

## Conclusion

Every inequality that depends only on k, on the forced multiplicities, and on the row sum along an edge star holds at k = 14. It also holds at k = 22, and the two-orbit quotient at k = 4 is positive semidefinite. One 4 × 4 principal minor of E₋₄ is negative, with witness vᵀ E₋₄ v = −1/2, and the same minor is positive at k = 22. The negativity is confined to the parallel filling of two disjoint twin-partner pairs. The crossed filling of those four orbits keeps every computed Gram matrix positive semidefinite, and every geometric type of at most four orbits has such a filling. The test does not exclude a quotient, and it does not empty cases 1 and 0.

hZ2 remains **PENDING**.

## Decision (2026-10-22): closed

The one obstruction this note found, the negative 4 × 4 minor of E₋₄ on the "parallel" filling of two disjoint mate-partner pairs, is **vacuous**. In that filling A′ is a Q = 1 neighbour of both B and B′, where B and B′ are mates and partners (Q(B, B′) = 2, Mq = 2). (U) at that pair gives c(B, B′) = 4 − 2 − 2 − 2u − 2v = 0 common neighbours, at every k. So the filling is already excluded by (U), before any positivity argument. The observation is from the controls session (docs/hz2_paths/08_literature.md), and I re-derived it from (U).

What remains valid: the four idempotents E₁₂, E₋₂, E₃, E₋₄ are exact in the algebra spanned by I, J, Q, Mq. Re-checked on 2026-10-22 in exact rational arithmetic: each is idempotent, they are pairwise orthogonal, sum to I, and are eigenprojections of Q, using Q² = 12I + 4J − Mq − Q, QMq = 8J − 2Mq, Mq² = 10Mq + 8J. Every principal block is therefore PSD for every quotient system. Path 3's Π equals E₃ exactly. These blocks found nothing:
- on the star-map data of 16 three-edge configurations (twin, defect, random; docs/hz2_paths/01_twin.md), all 3879 fully determined 4- and 5-orbit blocks of E₃, E₋₄, F₃, F₋₄ are PSD;
- the screen of this note found a PSD filling for every type of at most 4 orbits.

Correction from the controls session: at k = 22 the value 184/32805 quoted above is the determinant of that block, not its least eigenvalue, which is about 0.070. The conclusion does not change.

The PSD route is closed unless a screen of 5 or more orbits finds a type with no PSD filling that (U) and (Ue) do not already exclude.
