# Path 4. Signed graphs with two eigenvalues

Date: 2026-10-21. Branch `feat/hz2-cube-and-conquer`. No Lean run, no solver, no commit.

Scope: the signed matrix `S` of a `QuotientSystem`, against the literature on signed graphs whose adjacency matrix has exactly two distinct eigenvalues. The impact to match is `noTwin`, which removed a whole case. Both open cases remain.

hZ2 stays PENDING. The calculations below yield neither `NoInvolutionOneFixed` nor an empty `QuotientSystem`.

## The matrix this path tests

`quotient_forward` produces a `QuotientSystem Q S`. The signed block is the odd matrix `S = Sg`. From `Conway/Z2Quotient.lean` and `Conway/Z2QuotientSpectrum.lean`, for an arbitrary system:

| fact | statement | where |
|---|---|---|
| `(S)` | `(S²) + S = 12 I − G` | `system_S`, from `quotient_S` |
| `(So)` | `S g_i = 0` | `sys_So`, from `quotient_So` |
| degree | `Σ_w (S o w)² = 10` | `row_square` |
| diagonal of `G` | `G o o = 2`, so `tr G = 84` | `G_diag`, `trace_G` |
| cubic | `S(S − 3I)(S + 4I) = 0` | `S_cubic` |
| factor | `(S − 3I)(S + 4I) = −G` | `S_factor` |
| trace | `tr S = 0` | `trace_S`, because `S` has zero diagonal |

`S` is symmetric, has zero diagonal, and has entries in `{-1, 0, 1}` (`Sg_symm`, `Sg_diag`, `Sg_range`). `Q_one_iff` says the nonzero entries of `S` are exactly the positions where `Q = 1`. `Q_row` and `Q_two_unique` give row sum 12 with a single entry 2. `Sg_range` puts `S` equal to 0 at that partner. `row_square` says the sum of squares on the row is 10, and the entries lie in `{-1, 0, 1}`, so the row has ten entries `±1`. The underlying graph of `S` is simple and 10-regular on 42 vertices, and `S` is its signed adjacency matrix. Equations `(U)` and `(Ue)` constrain `Q`. The papers below do not take them as hypotheses.

`gram` gives `Σ_o (g i o)(g i o) = 12`, so each `g_i` is nonzero. With `(So)`, the eigenvalue 0 occurs. `G` is not zero, because its diagonal equals 2.

The spectrum file records these theorems as PROVED (choice-free). `docs/hZ2_quotient.md` reports a worker compile whose axiom lines lie in `[propext, Quot.sound]`, and records that the lead has not re-run it. This pass did not re-run it. `count_b` and `count_c` remain arithmetic: the file does not prove that the geometric multiplicities are `0⁷`, `3²⁰`, `(-4)¹⁵`. The argument below does not use those multiplicities.

## Three eigenvalues, read off the cubic

`S_cubic` says the minimal polynomial of `S` divides `x(x − 3)(x + 4)`. Each proper divisor fails on a `QuotientSystem`.

- `S = 0` contradicts `row_square`, whose value is 10.
- `S = 3I` and `S = −4I` contradict the zero diagonal.
- `(S − 3I)(S + 4I) = 0` contradicts `S_factor`, because that product equals `−G` and `G o o = 2`.
- `S(S − 3I) = 0` means `S² = 3S`. The diagonal of `(S)` is then `0 = 12 − 2`.
- `S(S + 4I) = 0` means `S² = −4S`. The same diagonal is `0 = 12 − 2`.

The minimal polynomial is therefore `x(x − 3)(x + 4)`. The eigenvalues of `S` are 0, 3, and −4. A signed graph with exactly two distinct eigenvalues has minimal polynomial of degree 2. `S` is outside that class.

The same diagonal blocks the two-eigenvalue degree formula. Ramezani's Lemma 1 in arXiv:1511.03511 states that if the eigenvalues are exactly `λ` and `μ`, then

`A² − (λ + μ) A + λμ I = 0`,

and the underlying degree equals `−λμ`. The pair `{3, −4}` forces degree `12` and the matrix equation `A² + A − 12 I = 0`. Here the degree is 10, and `S² + S − 12 I = −G ≠ 0`. The pair `{0, 3}` or `{0, −4}` forces degree 0. Both disagree with `row_square`.

Switching by a diagonal `±1` matrix preserves the spectrum, as in the resigning paragraph of the same arXiv note, and the eigenvalue 0 stays.

`system_S` rearranges to `G = 12 I − S² − S`, so `ker G` is invariant under `S`. On that kernel, an eigenvector has eigenvalue 3 or −4 (`eigen_kerG`). In the vertex basis, `S` has three eigenvalues and ten nonzeros per row. The papers classify signed adjacency matrices. The action on `ker G` is the operator on that invariant subspace.

## What the papers actually assume

The texts below were read as named. Where only an abstract was available, the note says so. No paper states a nonexistence theorem whose hypotheses are the equations `(U)`, `(Ue)`, `(S)`, `(So)` on 42 vertices of signed degree 10.

**Ramezani, arXiv:1511.03511, Lemma 1.** A signed graph with exactly two distinct eigenvalues has regular underlying graph, of degree `−λμ`. Section 2.1 treats the complete case: a regular two-graph is a signing of `K_n`. On 42 vertices that underlying graph is 41-regular. The support of `S` is 10-regular. The reference list of Ramezani, Rowlinson, and Stanić, Czechoslovak Math. J. (the PDF of "Signed graphs with at most three eigenvalues"), lists a journal version of the same title as Util. Math. 114 (2020) 33-48. That journal text was not compared with the arXiv. The text read is the arXiv HTML.

**Ramezani, arXiv:1909.06817, Theorem 1.1 and Theorem 2.2.** Theorem 1.1 states that a signed graph has exactly two eigenvalues if and only if it is an FSRSG, in the sense of that paper, with parameter `ρ = 0`. The matrix form read there is `A² − t A − k I = 0`. The acronym FSRSG is not expanded in the arXiv HTML. Theorem 2.2 lists every admissible pair for underlying degrees 5 through 10. For degree 10 the pairs are

`(t, λ₁, λ₂) ∈ {(9, 10, −1), (3, 5, −2), (0, √10, −√10), (−3, 2, −5), (−9, 1, −10)}`.

The pair `(−1, 3, −4)` has product `−12`, so the degree formula puts it at degree 12. The table stops at degree 10. The abstract states that each listed parameter is realized by an example. The list records two-eigenvalue graphs of degree 10. A 10-regular signing with three eigenvalues lies outside it. Published as Linear Multilinear Algebra (2022). The text read is the arXiv HTML. MaRDI records the journal date 9 March 2022. Journal page numbers were not checked.

**Ghasemian and Fath-Tabar, Filomat 31:20 (2017) 6393-6400.** Theorem 2.1 quotes the regularity lemma. Theorem 2.2 assumes a triangle-free underlying graph and exactly two eigenvalues, and concludes that the eigenvalues are `±√k` and that `A² = k I`. The classification that follows is for triangle-free underlying graphs of degree 3 and of degree 4. The spectrum of `S` is `{0, 3, −4}`, and the degree is 10. The triangle-free hypothesis was not tested, because the two-eigenvalue hypothesis already fails.

**Hou, Tang, and Wang, Discrete Math. 342 (2019) 111615.** The abstract states a classification of simple connected signed graphs with maximum degree at most 4 and exactly two adjacency eigenvalues, including an infinite 4-regular family. The body was not read. The degree of `S` is 10, and `S` has three eigenvalues.

**Stanić, Appl. Math. Comput. 364 (2020) 124627.** The abstract states that the paper completes the 3-regular and 4-regular lists, determines the examples whose least eigenvalue is at least `−2` except for exceptional signed graphs, settles order at most 10 by computer, and lists possible spectra for order at most 30. The PDF was not read. Order 42, degree 10, and least eigenvalue `−4` sit outside every bound named in the abstract. The spectra it lists are spectra of two-eigenvalue signed graphs.

**Stanić, Ars Math. Contemp., DOI 10.26493/1855-3974.2329.97a.** Theorem 3.1 classifies connected signed graphs of degree 5 with two eigenvalues. Lemma 3.2: degree 5 and two asymmetric eigenvalues implies switching equivalence to `K₆` or `−K₆`. The extracted publisher text was read. The degree here is 10. MaRDI dates the article 20 July 2022.

**Greaves and Stanić, arXiv:2107.11556.** A signed `(0,2)`-graph is connected and has 0 or 2 common neighbours for every pair of vertices. The classification of those with exactly the eigenvalues `±λ` is for degree at most 6, and the spectrum is symmetric. The arXiv HTML was read. The spectrum of `S` is not symmetric, and the degree is 10. The common-neighbour count was not computed.

**Haemers and Topcu, arXiv:2301.01623.** The class determined there consists of the signed graphs whose eigenvalues are equal to `±1` except for at most two of them, counted with multiplicity. The introduction of the arXiv PDF was read. Every eigenvalue of `S` lies in `{0, 3, −4}`.

**Seidel matrices and regular two-graphs.** Stanić's degree-five paper records the standard translation: the Seidel matrix of a simple graph is the adjacency matrix of a complete signed graph, negative edges corresponding to the edges of that graph. The underlying graph is complete, so on 42 vertices it is 41-regular. The support of `S` is 10-regular.

**Stanić, Filomat, "A decomposition of signed graphs with two eigenvalues."** The abstract and the author's PDF of the introduction were read. The paper assumes a connected signed graph that already has two eigenvalues and that splits into induced subgraphs which also have two eigenvalues. `S` does not have two eigenvalues.

## What was not turned into a theorem

The cubic places `S` among signed graphs with exactly three eigenvalues. Anđelić, Koledin, and Stanić, Discuss. Math. Graph Theory, DOI 10.7151/dmgt.2279, treat that class. The abstract determines the regular examples that are signed line graphs or have degree 3, and reports a computer search up to 10 vertices. The degree here is 10 and the order is 42. The line-graph list was not compared with `{0, 3, −4}`. No such comparison is claimed.

Ramezani, Rowlinson, and Stanić, arXiv:1911.01113, bound the multiplicity of an eigenvalue outside `{0, ±1}`. Multiplicity bounds are already recorded as a failed attack in `docs/hZ2_quotient.md`. They were not reopened. The same document records the failed attacks by spectra, the mod-7 rank, the unforced mate, and the partner-type traces. The 2-adic genus, the 7-adic genus, oddity, frame traces, and the `Q`-only `Z₃` probe were not repeated.

Paley(9) and BvLS(243) are all-twin. This test leaves them unused. The diagonal identity holds for every `QuotientSystem`, including the twelve open subcases. `(S)` remains satisfiable under this test. The coefficient 12 in `(S)` is the `k = 14` count, and `G o o = 2` counts the two points of an orbit. The signed degree is `12 − 2 = 10`. The two-eigenvalue degree formula gives 12 for the pair `{3, −4}`. That gap is the identity `S_factor`. The papers above contain no nonexistence theorem with these hypotheses.

## Status

hZ2 is PENDING. The twelve subcases `Z2_c1_s{3,4,24,25,26,44,60}` and `Z2_c0_s{2,6,45,46,72}` stay open. `noInvolution_of_noQuotient` still needs the nonexistence of a `QuotientSystem`, which this direction does not give.

## Decision (2026-10-22): not pursued

The signed-graph literature does not apply, so this path is closed. Reasons:

- Σ has exactly three distinct eigenvalues, 0, 3 and −4: its minimal polynomial is x(x − 3)(x + 4), and every proper divisor contradicts `row_square` or the diagonal of (S) (G o o = 2). Every classification read (Ramezani, Hou–Tang–Wang, Stanić, Ghasemian–Fath-Tabar, Greaves–Stanić, Haemers–Topcu) assumes two eigenvalues, or symmetric spectra, or degree at most 6, or eigenvalues ±1 up to two exceptions.
- The pair {3, −4} on the 35-dimensional invariant subspace `ker G` would need signed degree 12 by the two-eigenvalue degree formula. The actual degree is 10, and the gap is exactly `S_factor` (−G ≠ 0). This is the identity every quotient system satisfies, not a contradiction.
- The three-eigenvalue literature (Anđelić–Koledin–Stanić) covers regular signed line graphs, degree 3, and computer searches up to 10 vertices. Order 42 and degree 10 lie outside it.

Reopen only if a nonexistence theorem for regular signed graphs with spectrum {0, 3, −4} and a 7-dimensional kernel of this form is found in the literature. None was found on 2026-10-21.
