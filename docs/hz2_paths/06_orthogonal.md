# Path 6. The orthogonal matrix M/7

Date: 2026-10-21. Scope: the odd representation of a flip84-invariant residual, the symmetric matrix M = 2C + I with M^2 = 49 I, and the vectors of norms 3 and 4 in the associated rank-22 lattice. No Lean run, no solver, no lattice enumeration.

The norm-3 and norm-4 geometry is compatible with every quotient system. It leaves case 1 and case 0 open. hZ2 stays **PENDING**. The writeup is **EXPLORED**.

## The matrix

An involution fixes one vertex a and pairs the remaining 98 vertices. Odd functions vanish at a. In the basis

- u_i = e_{i^0} - e_{i^1} for the seven matching edges of N(a),
- d_O = e_{rep O} - e_{flip(rep O)} for the 42 far orbits,

the adjacency operator has matrix

```
C = [ -I_7    g ]
    [ g^T     Σ ]
```

with g the 7 × 42 matrix of the functions g_i from `Conway/Z2Quotient.lean`. The block form gives the top row: the twin edge contributes -u_i, and each far orbit O that meets edge i contributes g_i(O) d_O. The far block is Σ, because X acts by Σ on the odd vectors d_O. Equation (So), proved as `quotient_So`, is Σ g_i = 0. Equation (S), proved as `quotient_S`, is Σ^2 + Σ = 12 I - G with G = g^T g.

Set M = 2C + I. Then

```
M = [ -I_7    2g ]
    [ 2g^T   2Σ+I ]
```

The gram identity g g^T = 12 I_7 is the proved relation |g_i|^2 = 12, g_i · g_j = 0 (`gram` in `Conway/Z2QuotientSpectrum.lean`). With (S) and (So) it gives M^2 = 49 I_49. The same three identities give the symmetric factorisation M' = (7I - M)/2, M'^2 = 7 M'. Both identities are hand-derived. A quotient system that satisfies them has M^2 = 49 I.

Entries of M lie in {0, ±1, ±2}. Each row has squared length 49, hence exactly twelve entries of absolute value 2. The seven neighbourhood rows are the rows (-e_i, 2 g_i). Σ does not appear in those seven rows. A far row has diagonal +1, two entries ±2 in the neighbourhood block, and ten entries ±2 in the far block, matching a row of Σ with ten entries ±1.

The diagonal of M is -1 on the seven N(a) coordinates and +1 on the forty-two far coordinates. The N(a)/far split fixes it. O = M/7 is symmetric and satisfies O^2 = I, so O is orthogonal, with entries in {0, ±1/7, ±2/7}. The trace of M is -7 + 42 = 35, so the trace of O is 5. The eigenvalues of O are +1 and -1, with multiplicities 27 and 22.

## Vectors of norms 3 and 4

M' maps Z^49 onto a rank-22 lattice N inside the -1 eigenspace of O. The form B(v, w) = (v · w)/7 is integer-valued on N, because M'^2 = 7 M'. The forty-nine columns of M' are vectors of N:

| columns | B-norm | mutual inner products |
| --- | --- | --- |
| seven neighbourhood columns n_i | 4 | B(n_i, n_j) = 4 δ_ij |
| forty-two far columns p_O | 3 | B(p_O, p_{O'}) = -Σ_{O O'} ∈ {0, ±1} |
| cross terms |  | B(n_i, p_O) = -g_i(O) ∈ {0, ±1} |

Each p_O meets exactly two of the n_i. The seven vectors n_i are pairwise orthogonal and nonzero, so they are linearly independent. The component of p_O orthogonal to all of them has B-norm 3 - 2/4 = 5/2. The 42 × 42 gram matrix of those components is

```
(Σ^2 - 3Σ) / 4.
```

Σ is symmetric (`Sg_symm`), so it is diagonalisable over R. G = 12 I - Σ^2 - Σ has rank 7: the rows g_i are orthogonal of norm 12, G g_i = 12 g_i, and the image of G is their span. Σ vanishes on that span by (So), and on its orthogonal complement Σ^2 + Σ - 12 I = 0, so the only eigenvalues there are 3 and -4. The trace of Σ is 0. The unique solution is eigenvalues 0, 3, -4 with multiplicities 7, 20, 15. This multiplicity count is hand-derived here. In `Conway/Z2QuotientSpectrum.lean`, `count_b` and `count_c` are the unique solution of the same counting equations. The geometric multiplicities are the argument in this paragraph.

On those eigenspaces the perpendicular gram has eigenvalues 0, 0, and 7. The 0-eigenspace and the 3-eigenspace of Σ both contribute 0, so only their sum 27 appears. The -4 eigenspace contributes eigenvalue 7 with multiplicity 15. The perpendicular gram is positive semidefinite of rank 15, equal to 22 - 7. Its diagonal entries are all 5/2, and 42 · 5/2 = 105 = 15 · 7.

The same arithmetic matches the diagonal to the signature. For a symmetric orthogonal matrix, O_jj = 2 ||Π_+ e_j||^2 - 1. The diagonal -1/7 on N(a) and +1/7 on the far coordinates means

```
||Π_- e_j||^2 = 4/7 on the seven neighbourhood coordinates,
||Π_- e_j||^2 = 3/7 on the forty-two far coordinates.
```

These sum to 4 + 18 = 22, the multiplicity of eigenvalue -1. The +1 masses sum to 3 + 24 = 27.

A direct count on the repository's representatives (smaller point of the pair even, as in `rep`) gives the frame products G(O, O') for O ≠ O'. Among the 861 unordered pairs, G equals 0 on 441 pairs, +1 on 280 pairs, and -1 on 140 pairs. The two orbits over one edge-pair have G = 0. Each g_i has twelve nonzero entries. Swapping the two ends of an edge multiplies one row of g by -1 and preserves every product g_i(O) g_i(O'), so the three counts are unchanged. This G is the matrix already present in (S). The perpendicular gram still has eigenvalues 0 and 7.

The norm-2 vector (n_i + n_j)/2 suggested by the orthogonal frame has a half-integer coordinate on any orbit that meets exactly one of the two edges. It lies outside Z^49, hence outside N.

Every identity in this section holds for a quotient system. The perpendicular gram is 7 times the projector onto the -4 eigenspace of Σ, rewritten in the orthogonal complement of the seven norm-4 vectors. A quotient system that satisfies (S) and (So) satisfies the norm-3 and norm-4 geometry, including the fixed diagonal.

## Literature

No classification of orthogonal matrices with denominator 7 forbids this diagonal.

- Djoković, Severini, and Szöllősi, Electronic Journal of Linear Algebra 18 (2009), 649-673, study zero-patterns of rational orthogonal matrices. The comparison with real orthogonal matrices is proved for order at most 5. The symmetric case is stated as a conjecture, with a restriction on the trace and with constructions such as the Grover matrix. Order 49, denominator 7, and the diagonal (-1/7)^7, (+1/7)^42 lie outside that paper.
- Liebeck and Osborne, American Mathematical Monthly 98 (1991), 131-133, generate every rational orthogonal matrix from a rational skew-symmetric matrix by Cayley's formula, after a diagonal sign change that moves eigenvalue 1 off the matrix. Applied to denominator 7, the formula leaves the diagonal free.
- Published weighing-matrix lists classify matrices with entries in {0, ±1}. Chan, Rodger, and Seberry, and later Harada and Munemasa (arXiv:1011.5382), treat small weight or small order. A symmetric matrix of order 49 with entries in {0, ±1, ±2} and square 49 I lies outside those lists.
- MathOverflow question 116219 asks for the number of rational orthogonal matrices with a fixed denominator. The discussion gives the n = 2 count, through the theta series of Z^2. Dimension 49 is not treated.

## Scope of the identities

The matrix M is built from every quotient system, through (S) and (So) and the fixed frame g. Case 1 and case 0 give the same diagonal, the same signature (27, 22), and the same gram spectrum 0^27, 7^15 on the norm-3 projections. The twelve subcases are Z2_c1_s{3,4,24,25,26,44,60} and Z2_c0_s{2,6,45,46,72}.

Paley(9) has restricted eigenvalue gap 3, and BvLS(243) has gap 9. Denominator 7 occurs for gap 7. That gap is the k = 14 discriminant: (μ - λ)^2 + 4(k - μ) = 4k - 7 equals 49 only for k = 14. The norm-3 and norm-4 identities hold for every quotient system with this gap.

The genus, the 2-adic and 7-adic symbols, and the oddity stay as previously recorded.

## Status

hZ2 (`NoInvolutionOneFixed`) is **PENDING**. This note gives no derivation of `NoInvolutionOneFixed` and no derivation of the nonexistence of a `QuotientSystem` from the equations in `Conway/Z2Quotient.lean`. `noInvolution_of_noQuotient` remains an implication whose hypothesis is open.

## Decision (2026-10-22): not pursued

This path is closed. Reasons:

- Every structure derived here holds for every quotient system: M² = 49 I, signature (27, 22), the fixed diagonal (−1/7 on N(a), +1/7 on the far orbits), the norm-3 and norm-4 vectors and their inner products. Cases 1 and 0 satisfy all of it, so nothing here can delete either case.
- The only positivity condition is automatic. The Gram matrix of the norm-3 vectors orthogonal to the frame is (Σ² − 3Σ)/4 = 7 · (projector onto the −4 eigenspace of Σ), which is positive semidefinite for any symmetric Σ satisfying (S) and (So).
- No classification of rational orthogonal matrices with denominator 7 (Djoković–Severini–Szöllősi, Liebeck–Osborne via Cayley's formula, the weighing-matrix lists) constrains order 49 with this diagonal. The genus-level invariants were already found consistent (Track B, Researcher Opus, 2026-10-21).

Consequence for other paths: positivity conditions that can bite must be finer than the spectral projectors of Σ. Path 5 should test local Gram blocks, such as the projection Π of path 3, and not the global projectors, which are PSD by construction.
