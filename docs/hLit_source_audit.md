# Source audit of `ConwayLiteratureBounds` (hLit), 2026-10-16

Sources read: `references/paper_makhnev_minakova_2004.pdf` (Discrete Math. Appl. 14 (2004)
201–210, English translation), `references/paper_behbahani_lam_2011.pdf` (Discrete Math. 311
(2011) 132–144).

## Makhnev–Minakova 2004, Theorem 1 (theory: graph lemmas + Higman character method)

For srg(99, 14, 1, 2), G = Aut, g of prime order, Ω = Fix(g), one of:
1. Ω is a single vertex and |g| ∈ {2, 7};
2. Ω is empty and |g| ∈ {3, 11};
3. Ω is a triangle and |g| = 3.

Proof structure:
- Proposition 1 (odd prime): Ω ∈ {empty (|g| = 3, 11), singleton (7), triangle (3),
  3x3 lattice (5)}.
- Proposition 2 (involution): Ω ∈ {singleton, triangle, three triangles, vertex + two
  triangles, four vertices + triangle, n-coclique n = 3, 5, 7, 3x3 lattice}; Lemmas 2–5.
- Character value on the 54-dimensional eigenspace:
  χ₂(g) = (4 α₀(g) + α₁(g) − 18) / 7, α₀ = #fixed points, α₁ = #{x : x ~ x^g}.
  Integrality of χ₂ excludes every involution case except the singleton, and gives
  Lemma 6 (empty Ω: |g| = 11 with α₁ = 11, or |g| = 3 with α₁ = 3w, w ≡ 6 mod 7),
  Lemma 7 (triangle Ω: w ∈ {2, 9, 16}), Lemma 8 (no 3x3 lattice, excludes |g| = 5).

## Behbahani–Lam 2011

Section 4: "After several years of computation involving hundreds of Intel-based linux
machines ... if a srg(99, 14, 1, 2) exists, then p = 2 or 3." The exclusion of p = 7 and
p = 11 is a computer search over orbit matrices and their extensions, not a written proof.

## Mapping to `ConwayLiteratureBounds` (Conway/CauchyReduction.lean)

| Field | Claim | Source | Kind |
|---|---|---|---|
| `involution_fixed` | involution has exactly one fixed point | MM Thm 1(1) | theory |
| `order3_fixed` | order 3: 0 or 3 fixed points | MM Thm 1(2,3) | theory |
| `prime_order` | p ∈ {2, 3, 7} | MM Thm 1 gives {2, 3, 7, 11}; p = 11 removed only by BL computation | theory + computation |

The statements match the sources. p = 7 is refuted in Lean (Z7FinalClosure). p = 11 must be
refuted independently (MM: Ω empty, α₁ = 11, 4 coclique orbits and 5 11-gon orbits).

## Formalization plan

1. χ₂ integrality in Lean: 7 ∣ α₁ + 4α₀ − 18 for every automorphism (square-zero method,
   H = 11A + 44I + 5J, H² = 7(121A + 484I + 671J)).
2. Fixed-subgraph structure (MM Propositions 1, 2, Lemmas 2–8): elementary graph counting.
3. p = 11: small group-ring CNF (9 orbits of size 11), Lean-exported, refuted on omarchy.

## Status after 2026-10-16 work (Lean, choice-free unless noted)

- prime_order: `PrimeOrbits.prime_order_cases` (p ∈ {2,3,5,7,11}), `NoOrder5.conway_no_order5`,
  `PrimeOrbits.order11_fpf`; wired through `literatureBounds_of_narrow`. PROVED.
- order3_fixed: `Order3Fixed.conway_order3_fixed`. PROVED.
- Remaining hLit clauses: `no_order11_fpf` (fixed-point-free order 11) and `involution_fixed`.
- Order 11 frame: `order11_fpf_induces_orbit_matrix` (a fpf order-11 automorphism gives a
  `Z11OrbitMatrix`, 9x9, diagonal ∈ {0,2,4}, entries ≤ 5). PROVED.

### Cross-checks for order 11 (EXPLORED: Python tooling, not Lean certificates)

- Exhaustive row-shape search (7 row shapes, row 0 sorted): 0 solutions; consistent partial
  matrices by completed rows {1: 7, 2: 520, 3: 1557, 4: 1900, 5: 1180, 6: 6, 7: 0}. Positive
  control srg(9,4,1,2) with an order-3 translation: solutions found.
- Orbit-matrix CNF (`scripts/orbit_matrix_encoding.py`, sizes 11 x 9, diagonal {0,2,4},
  entries ≤ 5, row 0 non-increasing), omarchy `~/conway_kit/p11_probe_20261016/p11_orbit9_sorted.cnf`
  sha256 56f06fc14235b4912ba1bdb34eddebc9f8871650333a93616a73388a6ae38ad2:
  CaDiCaL 1.9.5 `s UNSATISFIABLE` (153374 conflicts, 1067 s), DRAT 123145096 bytes
  (sha256 69f40fe37091396af3c48443c9b61d309c478b36b2fb7b8e553ad9009e1cb971), drat-trim
  `s VERIFIED` (core 295369 clauses); Kissat 4.0.4 also `s UNSATISFIABLE`, drat-trim `s VERIFIED`.
- Agrees with Behbahani–Lam thesis (2009), Appendix table for srg(99,14,1,2): p = 11, 0 fixed
  points, 0 orbit matrices.
