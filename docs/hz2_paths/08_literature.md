# Path 8. Literature after 2024, and techniques that might act on cases 1 and 0

Date: 2026-10-22. Branch `feat/hz2-cube-and-conquer`. Read-only research. No Lean, no solver, no change to any other file. The only computations are small Python checks on the Mac, listed in the appendix. Their status is **EXPLORED**.

This note adds to docs/hZ2_literature.md. It does not re-audit MM04, Mak09, BL11, Beh09, CM20, CW25, Tha26 or the Djematene order-3 review.

Read levels used below:
- **full**: I read the whole text, or every section that carries the cited statement.
- **full (summarised)**: the full HTML text was passed through the WebFetch summariser, and I read its extraction, not the page itself. Statements quoted from such a source are as reliable as that extraction.
- **partial**: I read the named sections only.
- **abstract**: abstract, a zbMATH review, or a search-engine snippet of the abstract.
- **cited**: I saw only a citation.

## Short answer

1. No source I read proves hZ2, and none deletes case 1 or case 0. hZ2 stays **PENDING**.
2. **New positive controls (most useful finding).** Djematene's public data (October 2026, not refereed) contain two graphs Γ₃ and Γ₄ with parameters srg(243, 22, 1, 2) that are not BvLS. I checked their parameters with my own script. In both graphs, an involution fixing exactly one vertex a exists for many choices of a, and it is **not all-twin**:
   - in Γ₃ the partner types 0, 1 and 2 all occur;
   - in Γ₄ the partner types 1 and 2 occur.

   These are the first known structures in which the k = 22 analogues of cases 1 and 0 are realised. Any argument against cases 1 or 0 that does not use k = 14 must fail on them. Status: EXPLORED (direct finite check, appendix).
3. Makhnev 1988 (zbMATH review, Theorem 2) states that no srg(99, 14, 1, 2) satisfies condition (*): two lines joined by at least two edges are joined by exactly three. At the fixed vertex of an involution, the twin property is exactly (*) restricted to the lines through a. So Makhnev's theorem is the global, involution-free relative of `noTwin`. It does not touch cases 1 and 0. I have not read the paper itself.
4. Makhnev 2010 (J. Math. Sci. 166) is identified. It is Zbl 1288.05002, "On automorphisms of distance-regular graphs", J. Math. Sci. (N.Y.) 166, no. 6, 733–742, translated from Fundam. Prikl. Mat. 15, no. 1, 65–79 (2009). It is a survey. Its full text was not reachable (mathnet.ru and the MSU mirror refused connections), so Corollary 2.4 is still not inspected.
5. Djematene's order-2 manuscript (draft of 7 October 2026) states the result that would give hZ2. By its own §"Verification", no independent expert has read it, its ≈2.6·10⁷ search exclusions rest on one program without certificates, and part of its transfer step had not been recertified. I found no independent check of it.
6. The October 2026 sum-of-squares preprint (arXiv:2610.16266) does not prove nonexistence. Its key statement is labelled a conjecture, and it is false as stated: eleven disjoint copies of Paley(9) contradict it (§(a), row SOS26).

## (a) Sources

Relevance values follow the request: none / context / technique / applies.

| key | source | what it proves (statement, number) | read level | relevance |
|---|---|---|---|---|
| DjS | D. Djematene, "A second strongly regular graph with parameters (243,22,1,2)", GitHub `amazing-source/strongly-regular-graphs-research`, commit a4237a90e7 (2026-10-11), `papers/srg243_second/srg243_second.tex`; and `results/srg243_family/README.md` | Theorem 1: an srg(243,22,1,2) Γ′ not isomorphic to BvLS, \|Aut\| = 4320, orbits 3, 60, 180. Lemma 2: for BvLS and any triangle, each far row of the linear system has exactly two solutions. Proposition (twist): Γ′ violates Makhnev's (*). Corollary: Reimbayev's conjecture is false. Proposition (GM): no Godsil–McKay switching set for k ∈ {14, 22, 112, 994}. The README adds Γ₃ (\|Aut\| 864) and Γ₄ (\|Aut\| 3888). Unrefereed. Classification statements rest on private computations. | full (tex and README); edge lists checked by me | **applies** (as positive controls, see (b)1) |
| Mak88 | A. A. Makhnev, "Strongly regular graphs with λ = 1", Mat. Zametki 44(5) (1988) 667–672; Math. Notes 44 (1988) 847–850; Zbl 0737.05078 | Review: Theorem 1: an srg with λ = 1 satisfying (*) has μ ≤ 3 or is (27,10,1,5). Theorem 2: no srg(99,14,1,2) and no srg(115,18,1,3) satisfies (*). | full (English translation, read 2026-10-31; see §(b)2) | technique; does not localise (§(b)2) |
| Mak10 | A. A. Makhnev, "On automorphisms of distance-regular graphs", J. Math. Sci. 166(6) (2010) 733–742; translation of Fundam. Prikl. Mat. 15(1) (2009) 65–79; Zbl 1288.05002 | Survey of IMM UB RAS results and Higman's method (Gale record). Corollary 2.4, as quoted by CW25 and docs/hZ2_literature.md G1, **not inspected**. | cited (bibliographic record only) | context |
| Dj2 | D. Djematene, "A strongly regular graph with parameters (99,14,1,2) has no automorphism of order two", draft of 7 Oct 2026, same repository, `papers/conway99_order2/order2.tex` | Theorem 1: no automorphism of order 2. The hand part (§§2–5): one fixed vertex; signed quotient S on the 49 odd orbits with S² + S = 12I and spectrum 3²⁷, (−4)²²; a rank-22 tight frame of 49 vectors; det N a power of 7; min N* ≥ 8/7; embedding in one of Borcherds' 156 odd unimodular rank-24 lattices without norm-1 vectors. The computer part: Lemmas T₁₆, T₁₈, T₂₀ and the exclusion of the 156 lattices. | partial (abstract, §§1, 3, Lemma "Twins", §"Verification" in full) | context |
| Ish26 | Y. Ishida, "No involutions in the missing Moore graph", arXiv:2606.29183v2 (8 Jul 2026) | Theorem 4.1 (trace = rank: tr(x \| K⊗L) = rank_κ(E[F] mod 𝔪) for an idempotent E commuting with x of prime order p, F = Fix x). Proposition 4.4 is the srg form. Theorem 1.1: the (3250,57,0,1) Moore graph has no involution. Proposition 8.7: an order-3 automorphism of a 99-graph has Fix = ∅ and a₁ = 18, or Fix ≅ K₃ and a₁ = 6. For involutions of the 99-graph the identity recovers a₁ = 14 (§8). | full (summarised) | technique (checked: no new constraint, (b)5) |
| BR13 | A. V. Bondarenko, D. V. Radchenko, "On a family of strongly regular graphs with λ = 1", JCTB 103 (2013) 521–531; arXiv:1201.0383v3 | Theorem 1: an srg((n²+3n−1)², n²(n+3), 1, n(n+1)) exists only for n ∈ {1, 2, 4}. Proposition 1 (n ≥ 2): the switch σ of the matched pairs of N(v∞) extends uniquely to an automorphism. The proof uses g = k, so the vectors of N(v∞) form a basis of R^g. Proposition 2: V is an F₃-space with σ_v(u) = −(u+v). Theorem 2: srg(729,112,1,20) is unique. | full | technique |
| BPR17 | A. V. Bondarenko, A. Prymak, D. Radchenko, "Non-existence of (76,30,8,14) strongly regular graph", LAA 527 (2017) 53–72; arXiv:1410.6748v3 | Theorem 1.1: no srg(76,30,8,14). Proposition 2.1: Gram matrices of vertex subsets are PSD of rank ≤ g. Inequality (3.1): Cauchy–Schwarz for zonal harmonics Z_{n,t}. Theorem 3.3: a lower bound on the number of K₄, using point sets that mix vertices and normalised edge midpoints. Corollary 3.4: the graph contains a K₄. Lemma 4.1: reduction to three induced substructures, of which two are finished by computer (< 2 h). | partial (§§1–3 in full, §4 through Lemma 4.1) | technique |
| BMPRV | Bondarenko, Mellit, Prymak, Radchenko, Viazovska, "There is no strongly regular graph with parameters (460,153,32,60)", arXiv:1509.06286 | No srg(460,153,32,60). Method per snippet: K₄ lower bound plus Euclidean representation. | abstract (search snippet) | context |
| AM18 | J. Azarija, T. Marc, "There is no (75,32,10,16) strongly regular graph", LAA 557 (2018); arXiv:1509.05933 | No srg(75,32,10,16). Method per abstract: a large induced structure plus star complements, and a maximal-clique algorithm. Code at github.com/jazarija/SRG75321016. Same authors: no srg(95,40,12,20), arXiv:1603.02032. | abstract | context (star complements closed by path 3) |
| CD08 | K. Coolsaet, J. Degraer, "Using algebraic properties of minimal idempotents for exhaustive computer generation of association schemes", EJC 15 (2008) R30 | Isomorph-free exhaustive generation pruned by two conditions: the minimal idempotents are PSD and have known rank. Uniqueness of srg(126,50,13,24). | abstract | technique |
| Deg07 | J. Degraer, PhD thesis, Ghent 2007 | Cited by BPR17 for non-exhaustive numerical evidence on (76,30,8,14) (§6.1.6, p. 204). | cited | none |
| Rei24 | R. Reimbayev, "The lower bound for number of hexagons in strongly regular graphs with parameters λ = 1 and μ = 2", arXiv:2409.10620v1 (16 Sep 2024) | Theorem 2: #induced hexagons ≥ H₀ = n k (k−2)(2k²−21k+53)/12, with equality iff n₃ = 0, i.e. iff (*). Conjectures equality for every such graph; DjS refutes the conjecture with Γ′. | full (summarised) | context |
| Rei25 | R. Reimbayev, "The subgraphs of order six of the family of strongly regular graphs with parameters λ = 1 and μ = 2", arXiv:2508.03377v2 (3 Nov 2025) | Lists the 6-vertex subgraphs of the family. | abstract | context |
| SOS26 | J. Natal, O. Al-saadi, "Towards a sum-of-squares proof for the nonexistence of Conway's 99-graph", arXiv:2610.16266v1 (12 Oct 2026) | Theorem 3: 231 triangles. Conjecture 5: a graph on 99 vertices with no diamond and no K₂,₃ has at most 55 triangles, from a numerical Lasserre/flag SDP. The paper itself calls this a conjecture with numerical support. **Conjecture 5 is false:** 11 disjoint copies of Paley(9) have 99 vertices, 66 triangles, at most 1 common neighbour per edge and at most 2 per pair (appendix A.1). | full (summarised) | none |
| Ker26 | A. Keramatipour, "Approaching the Conway-99 problem using SAT solvers", arXiv:2604.23037v2 (MPhil thesis, Cambridge 2023) | Experimental: SAT and pseudo-Boolean encodings with symmetry breaking reproduce small srgs; 12 h runs give no result for the 99-graph. No certificate. | partial (table of contents and grep of the local text `references/paper_keramatipour_clean.txt` in the main checkout) | context |
| Sel23 | N. Selub, "Conway's 99-graph problem: a Boolean satisfiability approach", UChicago REU 2023 | CNF encoding with symmetry breaking (per snippet). | abstract (snippet) | context |
| Gus | Elmar G., "Five new results on Conway's 99-graph problem", local `references/paper_elmar_guseinov.txt` (main checkout) | Claims include: G is not an induced subgraph of an srg(243,22,1,2); G contains no H(4,3); α(G) ≥ 10. Unrefereed. | partial (page 1 only) | none |
| Wil84 | H. A. Wilbrink, "On the (99,14,1,2) strongly regular graph", Papers dedicated to J. J. Seidel, EUT Report 84-WSK-03 (1984) 342–355 (as cited in Dj2) | unknown | cited | context |
| repos | GitHub: GrayTaylor/conway99, tonykoval/hunting-srg, YesterdaysLemon/conway-99-research, ikuto32/conway-99-graph | Self-published exploratory searches. None reports a certificate for hZ2 or for any case. | search listing only | none |

### Status of the Djematene order-2 work (question 1)

- The manuscript's own §"Verification" states several limits. The search exclusions (≈2.6·10⁷ pairs) are "the output of one program and carry no certificate". "A second, independently written search program does not exist". 4,163,099 transfers had not been recertified, of which at most 2,479,669 matter after its Corollary on Y1. The proof "has not been read by an independent expert", and no part is formalised.
- The repository README (11 Oct 2026) says the author reports the transfer check completed. It adds that this "records the author's updated status, rather than a new independent audit". The programs and the 90-page supplement with T₁₆, T₁₈, T₂₀ are private.
- Independent checks found: none. This repository has reviewed only the order-3 manuscript (`research/discriminant_obstruction/djematene_review/REVIEW.md`).
- Status for this project: context. Its theorem is equivalent to hZ2 together with the one-fixed-point lemma, but it is not checkable here.

Side note on a repository document. `proofs/borcherds_lattices/audit_report.md` (main checkout, uncommitted) says "the σ-odd subspace E(−4)₋ has dimension exactly 24". The character values χ₃(t) = χ₋₄(t) = 0, forced by α₀ = 1 and α₁ = 14, give dimension 22. Dj2 §3 also says rank 22, and the lattice reaches rank 24 only after two norm-7 vectors are glued on. The sentence is false as worded. I did not audit the rest of that report.

## (b) How the technique and applies entries would act

### 1. Γ₃ and Γ₄: k = 22 controls for cases 1 and 0 (applies)

**What was checked.** I used the edge lists from commit a4237a90e7, with sha256 in the appendix. For each vertex a, the script builds σ_a: the twin map on N(a), the identity at a, and {p, u} ↦ {p′, u′} on far vertices, using the μ-pair N(w) ∩ N(a). It then tests whether σ_a is an automorphism. An involution that fixes exactly a and acts on N(a) as the twin map must equal σ_a, because a far vertex is determined by its μ-pair. At k = 14 the twin action is forced (`Z2Block.t_swaps`). At k = 22 the script does not exclude other involutions, which do not matter here.

| graph | vertices a with σ_a ∈ Aut | twin bits A (of 110) | partner types (orbit counts, type: count) | μ_p = twin | grids through a |
|---|---|---|---|---|---|
| BvLS | 243 | 110 | 2: 110 | 440/440 | 55 |
| Γ′ (`twin243.edges` = `srg243_new.edges`) | 3 | 110 | 2: 110 | (all-twin) | 55 |
| Γ₃ (`gamma3_aut864.edges`) | 27 | 46 | 0: 32, 1: 32, 2: 46 | 184/440 | 23 |
| Γ₄ (`gamma4_aut3888.edges`) | 81 | 62 | 1: 48, 2: 62 | 248/440 | 31 |

All four graphs pass k = 22, λ = 1, μ = 2 on all pairs. The script checks that the common neighbours of y and σ_a y form a single σ_a-orbit (the k = 22 form of `partner`). Per edge, the number of zero twin bits is 0, 6 or 8 in Γ₃, and 0, 4 or 6 in Γ₄; it is never 1, which agrees with block analysis §7. In both graphs the bit matrix a(i→j) is symmetric. It is the relation "same class" of a partition of the 10 non-special edges, with one edge related to all the others:
- Γ₃: classes {0,4,6,9}, {2,3}, {5,7,8,10}, universal edge 1;
- Γ₄: classes {0,2,5,6,9,10}, {3,4,7,8}, universal edge 1.

**What this changes.**
- The remark that "Paley(9) and BvLS are all-twin, so they cannot screen cases 1 and 0" is true of those two graphs only. At k = 22 there are now quotient systems with type-0 and type-1 partners. A candidate obstruction to case 1 or case 0 that does not use k = 14 (for example r − s = 7, 7 edges, 42 orbits, or the saturation 12 = 2 + C(5,2) of `noTwin`) is refuted by Γ₃ or Γ₄. It must be tested on them first.
- In Γ₃ and Γ₄ exactly one edge is twin on its whole row and column, and no other edge is. So at k = 22, twin star maps on one edge do not propagate, and they coexist with type-0 and type-1 partners. If the pending twin_e0 run (twin on edge 0 only) ends UNSAT at k = 14, that is a k = 14-specific fact. It would be worth a hand proof, because no k-generic argument can give it.
- The facts of 01_twin.md that two twin edges are impossible, and that near-twin draws die fast, have no k = 22 counterexample in these data: neither Γ₃ nor Γ₄ has two fully twin edges. They remain consistent with being k-generic, so the controls do not say whether they need k = 14.

**k = 14 input needed.** None for the screen. The screen exists to reject arguments that lack k = 14 input.

**Concrete first tests (Mac, Python, minutes).**
1. Export the 110-orbit quotient (P, Q₁, S) of Γ₃ at a = 18 and of Γ₄ at a = 3. Check the k = 22 forms of (U), (Ue), (S) and (So), and the predicted spectra Q: 20¹, (−2)¹⁰, 4⁵⁵, (−5)⁴⁴.
2. Run the path 2 census identities and the path 5 small-set minor screen on these real quotients. They must pass, and if one fails, the screen has an error.
3. Add a third control column, "Γ₃/Γ₄ (non-twin)", to every future obstruction table in docs/hz2_paths.
4. Optional, omarchy: a k = 22 version of the quotient CNF (`scripts/z2_quotient_cnf.py` with k as a parameter) on the normalised case-0 and case-1 units should be SAT. The Γ₃ quotient supplies a model to check the encoder against. This tests the encoder, not hZ2.

### 2. Makhnev 1988, condition (*) (technique)

The review states (*) as: any two triangles joined by at least two edges are joined by exactly three. For μ = 2, DjS states (*) as equivalent to "every two intersecting lines lie in a 3 × 3 grid". At the fixed vertex a, my own derivation in the grid coordinates gives this: the lines {a, p, p′} ⊂ E_i and {a, u, u′} ⊂ E_j lie in a common grid iff a(i→j) = a(j→i) = 1. So the twin property at a is exactly (*) for the 21 pairs of lines through a, and the number of grids through a is the number of edge pairs with both bits 1. The script counts grids this way. For BvLS and for the three vertices of Γ′ the count, 55 = C(11,2), agrees with the independent grid counts g(p) in DjS. For Γ₃ and Γ₄ (23 and 31) DjS gives no per-vertex values, so those two numbers have no independent check. Makhnev's Theorem 2 forbids (*) on the whole graph. `noTwin` forbids it at the one vertex a under the involution. Neither statement reaches cases 1 and 0, where (*) already fails at a.

What is needed is the proof of Theorem 2. If it is a count at one vertex, it might adapt to bound the number of non-grid line pairs at a, which is the quantity that separates cases 2, 1 and 0. The k = 14 input is unknown until the proof is read.

First test: obtain Math. Notes 44 (1988) 847–850 (4 pages; Springer DOI 10.1007/BF01158426, behind a login). Check whether the argument localises. Then test the localised count on Γ₃ and Γ₄ (23 and 31 grids through a) before any Lean work.

**Update 2026-10-31: the proof was read (Math. Notes 44, 847–850, full text). It does not localise.** The proof of Theorem 2 uses (*) at every triangle of the graph, not at one vertex:

1. Under (*) every quadrangle ABCD closes into a unique 3 × 3 grid ⟨A, B, C, D⟩ (p. 848).
2. Let Λ be the graph on triangles, adjacent when joined by exactly three edges. Lemma 6: Λ is edge-regular with k_Λ = 12 and λ_Λ = 1.
3. Lemma 7: each of the 60 points outside Γ(Δ) lies in exactly one triangle disjoint from Γ(Δ). The reason is that its six neighbours in [A], [B] and [C] are pairwise non-adjacent by (*), so six of its seven triangles meet Γ(Δ).
4. Lemmas 8 and 9: Δ, its 12 Λ-neighbours and these 20 triangles (33 triangles partitioning the 99 points) induce an srg(33, 12, 1, 6) in Λ that again satisfies (*).
5. Theorem 1 (λ = 1 with (*) forces μ ≤ 3 or (27, 10, 1, 5)) excludes that srg.

Every step starts from (*). At a, (*) for the 21 line pairs is the twin property, already excluded by `noTwin` and Theorem P. The open K-types r00–r07 are those in which at most 3 of the 21 pairs lie in a grid, so (*) fails for at least 18 of them, and no lemma above applies.

Without (*), the count of Lemma 7 at a t-invariant line Δ = E_i reads: (number of triangles disjoint from Γ(E_i)) = 20 + (Σ_X e(X))/3. Here X runs over the 60 outside points and e(X) is the number of edges among the six neighbours of X in [a], [p] and [p′]. Under t the two sides pair up orbit by orbit, and the integrality and parity conditions hold automatically, so this gives no constraint.

Verdict: Makhnev 1988 is the global ancestor of `noTwin`. It gives no tool for |K| ≤ 3. Its read level is now "full".

### 3. BPR harmonic Cauchy–Schwarz and Schoenberg positivity (technique)

BPR's new ingredient is inequality (3.1) for the zonal harmonic Z_{n,t} on point sets that are not vertex sets: normalised edge midpoints in Theorem 3.3. A principal minor of the Gram matrix is implied by global PSD, but this inequality is not, because Z_{n,t} is non-linear in the Gram entries. Path 5 found that the linear minors on edge stars are all PSD. The non-linear version has not been tested.

Proposed action on the star maps:
- Take S = star(p) ∪ star(p′), the 24 far vertices meeting one edge.
- Project their eigenvectors (E₋₄: p = −2/7, q = 1/28; E₃: p = 3/14, q = −1/21, my computation) orthogonally to the 15 vectors of {a} ∪ N(a), and renormalise.
- The projected Gram matrix of S is a function of (μ_p, ν̃_p) only. Pairs inside S always share an edge index, so their X values are fixed by the star maps (01_twin.md, Review), and the correction through {a} ∪ N(a) depends only on incidences.
- Schoenberg's theorem then requires Z_{n,t}(G_S) ⪰ 0 for every t ≥ 1, with n the ambient dimension: 44 or 54 can always be used, and 29 or 39 if the 15 root vectors are independent.

k = 14 input: the values p and q, the dimensions 44 and 54, and the 12-point stars. A test on one star is local to one edge. It can therefore only remove star-map pairs, which is the part 01_twin.md found hard for the solver.

First test (Mac, Python):
1. Compute Z_{n,t}(G_S) for t = 1..8 on the edge stars of Γ₃ and Γ₄ at k = 22. All must be PSD, which checks the code.
2. At k = 14, enumerate (μ_p, ν̃_p) up to the stabiliser of the edge. There are 10395 fixed-point-free involutions on 12 points for each map, so the raw product has about 1.1·10⁸ pairs, and fewer after the symmetry reduction and the local rules of 01_twin.md.
3. Count the pairs that fail some t. If the twin pair passes and many non-twin pairs fail, feed the failures as cubes to omarchy.

A second variant is a Theorem 3.3 analogue with point sets chosen by the involution, for example J = midpoints of the 2A type-2 Δ-edges. It gives an inequality in A together with finer pair counts, which needs an LP over those counts. Cases 1 and 0 force A ≤ 40, because at least one zero bit exists and a row never has exactly one zero. A bound A ≥ 41 would delete both cases. The census of path 2 found every A consistent with linear identities. An inequality can bite where identities do not, but there is no indication that it will.

### 4. Coolsaet–Degraer pruning (technique)

CD08 prune an isomorph-free generation with two tests on partial matrices: the minimal idempotents are PSD, and their ranks are known. 01_twin.md shows that a CDCL solver completes fixed star maps in under 1000 conflicts but cannot choose them. The natural use is a custom search over star maps, edge by edge, outside SAT. Each node gets the linear PSD and rank tests on the 99-vertex E₃ and E₋₄ restricted to the determined block, plus the Schoenberg tests of (b)3. Solved leaves then go to CaDiCaL with DRAT for certification.

k = 14 input: the idempotents and ranks 54 and 44. This changes how the branches are chosen; it is not a new constraint. It deletes a case only if the search exhausts it, so it is a route toward a certified case split, not a theorem.

First test: run the (b)3 enumeration with these pruning rules on one edge. Measure how many (μ_p, ν̃_p) classes survive, and compare with the twin_e0 and random-draw solver times.

### 5. Ishida's trace = rank identity (technique, checked, no bite)

With Fix(t) = {a}, the matrix E_θ[F] is the 1 × 1 entry m_θ/99: 54/99 and 44/99, both ≡ 0 mod 2. Both idempotents are 2-integral, because r − s = 7 and 99 are odd. The identity gives χ₃(t) = χ₋₄(t) = 0, that is a₁ = 14, which Ish26 §8 also records. I also applied Theorem 4.1, which allows any idempotent commuting with t, to the symmetric square S²(Z₂^X), whose t-fixed basis is the 50 multisets {a, a} and {u, tu}. Mod 2, E₃ ≡ A, since 7E₃ = A + 4I − (2/11)J. The resulting rank condition is rank_{F₂}(B̄) = 27 for the 50 × 50 orbit matrix B of A on the fixed space. That holds automatically: B̄ is the reduction of the Z₂-idempotent E₃ restricted to the fixed lattice, which has rank 27. This is my hand derivation, EXPLORED. It removes the identity as a source of new constraints for a single involution with one fixed point. Relevance: context only.

### 6. BR13 Proposition 1 (technique, does not transfer as is)

BR prove for their family what hZ2 needs in reverse: the twin switch at a vertex extends to an automorphism. Their two steps are:
1. Relation (4): each far vector x_u is an explicit combination of x_{v∞} and the vectors of N(v∞), which needs |N(v∞)| = k = g.
2. A determinant argument showing that B(u) ∪ C(u) ∪ D(u) is linearly independent, which bounds the census m_{n+1}.

For the 99-graph k = 14, g = 44 and f = 54, so step 1 fails and the projections of far vectors keep 29 or 39 free dimensions. Their Lemma 2 machinery (σ_u σ_v of order 3, the F₃ structure) needs an involution at every vertex. It says nothing about a single involution. The step that does survive is the use of inner-product bounds on linear dependences, inequality (12). It is subsumed by the PSD and Schoenberg tests of (b)3 and (b)4.

## (c) Ranked leads

Γ₃ and Γ₄ come before the list. They delete nothing, but they are the screen every lead below must pass. Their value is certain; their chance of deleting a case is zero.

1. **Schoenberg / harmonic positivity on projected edge stars, used as a pruner over star maps** ((b)3 with (b)4). It is cheap, it is local to one edge, it uses k = 14 through p, q and the dimensions, and it is new relative to paths 3–7. Estimate: about 5–10 % that it removes enough star-map classes to make a certified split of case 1 or case 0 feasible. Below 5 % that it deletes a case outright by hand.
2. **The proof of Makhnev 1988 Theorem 2** ((b)2). It is the only published argument that kills a twin-type grid condition for k = 14. If it localises, it is the natural ancestor of a case-1/case-0 count. Estimate: below 5 % that it deletes a case. It costs one paper fetch and a reading. (2026-10-31: read; it does not localise, see §(b)2.)
3. **A Theorem 3.3 analogue in the twin-bit count A** ((b)3, second variant). A bound A ≥ 41 would delete both cases at once. Estimate: below 3 %. Linear identities hold for every A, and the inequality has not been shown to depend on A in a useful direction.

None of these is expected to give hZ2 on its own.

## (d) Searches that found nothing useful

- A classification or nonexistence theorem for locally nK₂ (locally 7K₂) graphs beyond the srg results above: searched "locally nK2", "locally a perfect matching", "locally linear strongly regular". Not found. The nearest results are BR13 (the family with g = k), Mak88 ((*) is impossible for k = 14) and von der Flaass (quoted in the Mak88 review: Γ_Δ strongly regular forces k = 2μ).
- A result forcing the matching of N(p) to follow that of N(a), or propagation of a non-twin star map: not found. At k = 22, Γ₃ and Γ₄ show that neither holds without k-specific input.
- srg(65,32,15,16): searched for nonexistence. Not found. The latest source reached (the AM (95,40,12,20) preprint, 2016) calls it the smallest open case. I found no Bondarenko–Radchenko paper on it.
- Krein or triple-intersection hooks: Krein parameters of srg(99,14,1,2), computed by me: q¹₁₁ = 1629/49 and q²₂₂ = 649/49, both nonzero. The absolute bounds 1539 and 1034 are far above 99. No vanishing Krein parameter, so the triple-intersection-number method has no standard entry point. I did not search that literature further.
- Interlacing, Krein or Euclidean conditions specific to orbit matrices of an srg under an automorphism, beyond PSD of the idempotents: searched "orbit matrix … positive semidefinite interlacing quotient Krein equitable partition". Found only construction papers (directed srgs, orbit-matrix algorithms). Not found.
- The full text of Makhnev 2010 / 2009, of Makhnev 1988 and of Wilbrink 1984: not reachable (mathnet.ru and mech.math.msu.su refused connections, Springer requires a login, no PDF of the EUT report found). Update 2026-10-31: Antonio obtained Makhnev 1988 (read in full, §(b)2). The Makhnev 2009 Berlin slides (`references/slides_makhnev_2009.pdf`) add nothing on involutions beyond MM04: they restate the fixed-point classification and, as Corollary 1, that Aut(G) containing an involution has order dividing 42 (with 7 | |G|) or 6. They attribute to Wilbrink 1984 only the exclusion of order 11. Wilbrink 1984 and the 2010 survey text remain unread.
- Computational partial constructions of srg(99,14,1,2) with a certificate: none found. Tha26 reports a best partial score of 70.73 % (search snippet; Tha26 itself is audited in docs/hZ2_literature.md). Ker26 and Sel23 report no result. The GitHub projects report no certificate.
- An independent check of Djematene's order-2 computation: not found.

## Status

hZ2 is **PENDING**. No source read in full proves it. Dj2 claims it, but by its own account it rests on an uncertified single-program search and has not been reviewed. Cases 1 and 0 are not deleted by anything in this note. The Γ₃/Γ₄ finding is a control, EXPLORED, from a finite check on public unrefereed data. It shows that the k = 22 analogues of cases 1 and 0 occur, so any deletion of cases 1 and 0 at k = 14 must use arithmetic specific to k = 14.

## Appendix: computations (EXPLORED)

All runs were on the Mac with `python3 -I`, standard library only, about one minute each. The scripts are in the session scratchpad (`.../scratchpad/lit/sigma_test.py`, `sigma_detail.py`, `bits.py`, `krein.py`) and will not persist. The core test is reproduced here.

Inputs, from `amazing-source/strongly-regular-graphs-research` at commit a4237a90e7, `results/srg243_family/`:

```
bc15b2e9607a7e791dcd411a7489fbfa1635cfa020412b0eb9bc1d6a85dc5e29  bvls243.edges
7796454a050e96130cef18c2ef260ccf5c657d2afcf49e26f6d2306cf530886f  twin243.edges  (= papers/srg243_second/anc/srg243_new.edges)
99d82832ff2f114ab6cf8232ab9d609a111f2421599ad5dc59c1df6cca96ffe2  gamma3_aut864.edges
ae530a319df0338d0d48e7ca993b25b9ccbbaa57133fe46251cfd19765dbd37e  gamma4_aut3888.edges
```

```python
# sigma_a test: twin on N(a), {p,u} -> {p',u'} on far vertices; adj = list of neighbour sets
def sigma_a(n, adj, a):
    N = adj[a]; twin = {p: next(iter(adj[p] & N)) for p in N}
    far = [w for w in range(n) if w != a and w not in N]
    pair = {w: frozenset(adj[w] & N) for w in far}          # mu = 2
    byp = {pr: w for w, pr in pair.items()}
    s = list(range(n))
    for p in N: s[p] = twin[p]
    for w in far: s[w] = byp[frozenset(twin[x] for x in pair[w])]
    return s if all(s[y] in adj[s[x]] for x in range(n) for y in adj[x]) else None
# partner of orbit {y, s y}: (adj[y] & adj[s[y]]) minus N(a), asserted to be one s-orbit;
# type = |e(O) ∩ e(O*)| on edge indices; twin bit a(i->j) = [far(p, j0) ~ far(p, j1)], p in E_i.
```

A.1 (SOS26 counterexample): 11 disjoint copies of the 3 × 3 rook graph give 99 vertices and 66 triangles. Every edge has at most 1 common neighbour and every pair at most 2, so there is no diamond and no K₂,₃, induced or not. 66 > 55 contradicts Conjecture 5.

A.2 (Krein): q¹₁₁ = (f²/v)(1 + r³/k² − (r+1)³/(v−k−1)²) and its counterpart. For (9,4,1,2) the formula gives 1 and 1; for (243,22,1,2) it gives 81 and 37; for (99,14,1,2) it gives 1629/49 and 649/49.

## Controls Γ₃, Γ₄: tool validation and screens

Date: 2026-10-22, second pass. Status of everything in this section: **EXPLORED**. These are finite Python checks on public, unrefereed graphs at k = 22, and they say nothing directly about k = 14. hZ2 stays **PENDING**.

### Data and script

- `data/controls/` (untracked) holds byte-identical copies of the Γ₃, Γ₄, Γ′ and BvLS edge lists and the two generator files from `amazing-source/strongly-regular-graphs-research`, commit `a4237a90e77e285a6f6dd44edeab9d788440fc63`. They are licensed CC BY 4.0, which permits copies with attribution. Source URL, license and sha256 are in `data/controls/PROVENANCE.md`. The script refuses a file whose sha256 differs.
- `scripts/z2_nontwin_controls.py`, run with `python3 -I`. It imports `scripts/z2_quotient_cnf.py` and uses its `finish`, `check_system`, `encode`, `base_assignment` and `extends` unchanged. The star-map rules are those of `scripts/z2_starmap_probe.partial_X`, with 7 replaced by m.
- Conventions: points of N(a) are 2j + b, with edges numbered by their smaller vertex id and b = 0 at the smaller id; twin x ^ 1. Far vertex pairs (p, q) have p < q in distinct edges, in lexicographic order. The orbit representative is the pair with even smallest point, which reproduces `REP_TAB` at m = 7 (asserted). Q(o, w) = X(r_o, r_w) + X(r_o, flip r_w) and S(o, w) = X(r_o, r_w) − X(r_o, flip r_w). E, g, Mq and G come from `zq.finish`.

Commands, from the checkout root:

```
python3 -I scripts/z2_nontwin_controls.py involutions   # ~50 s
python3 -I scripts/z2_nontwin_controls.py validate      # ~2 min: check_system, star rules, screens 3a-3c
python3 -I scripts/z2_nontwin_controls.py cnf           # encode + extends on every Γ₃, Γ₄ quotient (hours)
python3 -I scripts/z2_nontwin_controls.py cnf data/controls 1   # one quotient per graph, ~4 min
```

### 1. Involutions with exactly one fixed vertex

Method: an automorphism fixing a is determined by its action on N(a), because each far vertex is determined by its μ-pair. The script enumerates the stabilizer of a by backtracking over matching-preserving bijections of N(a), and checks far–far adjacency as soon as both ends are determined. Every leaf is re-checked as a full automorphism. One vertex per orbit is enough, because stabilizers in one orbit are conjugate. The orbits are those of the group generated by verified automorphisms: Djematene's 6 generators each for Γ₃ and Γ₄, each checked first, and the twin involutions themselves for BvLS and Γ′. Within these assumptions the list is complete. It does not depend on nauty.

| graph | srg check | stabilizer orders (orbit size × \|Stab\|) | involutions with one fixed vertex | of twin type on N(a) |
|---|---|---|---|---|
| Γ₃ | k = 22, λ = 1, μ = 2 on all pairs | 108 × 8, 108 × 8, 27 × 32 | 27 (one per vertex of the 27-orbit) | 27 |
| Γ₄ | same | 81 × 48, 162 × 24 | 81 (one per vertex of the 81-orbit) | 81 |
| Γ′ | same | 3 × 1440, the rest 24 or 72 | 3 | 3 |
| BvLS | same | 243 × 15840 | 243 | 243 |
| Paley(9) | (4, 1, 2) | — | 9 | 9 |

The products 864, 3888 and 3,849,120 agree with the group orders that DjS reports from nauty. That is an independent check of the generators. Every involution found acts on N(a) as the twin map, so each is the σ_a of the first pass, and every one fits the quotient framework.

### 2. Tool validation on non-twin data

| check | Γ₃ (27 quotients) | Γ₄ (81 quotients) | BvLS (243) | Paley(9) (9) |
|---|---|---|---|---|
| a. `check_system`, all eleven conjuncts with k = 22 | 27 / 27 hold | 81 / 81 hold | 243 / 243 | 9 / 9 |
| c. star maps: fixed-point-free involutions, μ_{p′} = t μ_p t, ν̃_{p′} = t ν̃_p t, cross identity | all hold | all hold | all hold | all hold |
| c. the two rules reproduce X on edge-meeting pairs | 16500 pairs, 0 mismatches, each quotient | same | same | 12 pairs, 0 mismatches |
| b. `encode` + `extends` | 27 / 27 hold | 81 / 81 hold | (selftest) | (selftest) |

The CNF for m = 11 (110 orbits) has 5,753,055 variables (17,985 base) and 33,009,570 clauses. For b, "holds" means: the actual (Q, S) satisfies every clause, and unit propagation from the base assignment fixes every auxiliary variable (`extends` returns True only then).

No check failed. These are the first runs of `check_system`, the encoder and the star-map rules on quotients with partners of kind 1 and kind 0. Until now they had been run on all-twin data only.

### 3. Screens of the k = 14 statements

**a. Row kinds (02_census.md).** The general signatures follow from (Ue). For a row o, Σ_{v ∈ e(o)} (B-count on v) = n₁ + 2n₂, and (Ue) gives 0, 2 or 4 according as the partner meets both edges of o, one, or none. With n₀ + n₁ + n₂ = k − 4, the signatures (n₀, n₁, n₂) are:

| kind | partner | general | k = 14 | k = 22 | Γ₃ rows | Γ₄ rows | BvLS rows |
|---|---|---|---|---|---|---|---|
| 2 | mate | (k−4, 0, 0) | (10,0,0) | (18,0,0) | 1242 | 5022 | 26730 |
| 1 | Mq = 1 | (k−6, 2, 0) | (8,2,0) | (16,2,0) | 864 | 3888 | 0 |
| 0a | Mq = 0, mate not B | (k−8, 4, 0) | (6,4,0) | (14,4,0) | 864 | 0 | 0 |
| 0b | Mq = 0, mate B | (k−7, 2, 1) | (7,2,1) | (15,2,1) | 0 | 0 | 0 |

Every row has one of the predicted signatures. No row is a kind-1 row with the mate as B-neighbour, the would-be signature (k−5, 0, 1). The census rules hold on every row checked: the partner of a kind-1 row is kind 1 (864 and 3888 rows), and the mate of a kind-1 row is kind 1 (all of them; kind 0a never occurs as a kind-1 mate here). Kind 0b does not occur in any control. The k = 22 version of the census holds, and Γ₃ realises kinds 2, 1 and 0a together, Γ₄ kinds 2 and 1.

A k-general identity, derived here from the star-map definitions and the cross identity, and checked on every row of every control (2970, 8910, 26730 and 18 rows): for the representative (p, q) of o over base {i, j},

 Q(o, mate o) = a(i→j) + a(j→i).

Together with the kind table this gives: the bit matrix is symmetric at (i, j) iff no orbit over {i, j} is of kind 0b. The controls have no 0b row and symmetric bit matrices, consistent with this. 02_census.md has an integer point at k = 14 with every row of kind 0b, so symmetry is not a consequence of the linear census.

**b. The negative minor of 05_krein.md.** The filling is called "parallel" there: A′ is a B-neighbour of both B and B′ (Q(A′, B) = Q(A′, B′) = 1, Q(A, B) = Q(A, B′) = 0). Here B, B′ are mates and partners, and (U) at that pair gives c(B, B′) = 4 − 2 − 2 − 2u − 2v = 0: no common B-neighbour. **So (U) already excludes the parallel filling, at every k.** The negative 4 × 4 minor at k = 14 therefore removes a configuration that the quotient system never allows. It is not a new constraint. At k = 14, the same (U) argument and the partition of the 20 disjoint orbits between a mate-partner pair force the 2 × 2 pattern of two such pairs on disjoint bases to be a permutation matrix (crossed). That is the only pattern 05 found PSD.

On the controls, two mate-partner pairs on disjoint bases occur with these patterns (counts summed over all quotients of the graph):

| pattern of the four cross entries | Γ₃ | Γ₄ | BvLS |
|---|---|---|---|
| no 1 | 0 | 972 | 0 |
| one 1 | 4266 | 22842 | 240570 |
| crossed (two 1s, a permutation) | 0 | 972 | 0 |
| parallel (two 1s in one row) | 0 | 0 | 0 |

At k = 22 the E for eigenvalue −5 of Q is exactly 4/9 I + 4/135 J − 1/9 Q − 1/27 Mq on the Γ₃ quotient, with diagonal 2/5. The script computes it as the exact spectral projector and checks that it is a function of (Q, Mq). 05 does not print its k = 22 coefficients, but its k = 22 number 184/32805 is reproduced below, so the two agree. Its 4 × 4 blocks are PSD for all four patterns (exact principal-minor test). Correction to 05_krein.md: the value 184/32805 given there as the least eigenvalue of the parallel block at k = 22 is its determinant. The least eigenvalue is ≈ 0.0701. At k = 14, 05's coefficients give least eigenvalue ≈ −0.0275 on the parallel block, which matches its witness. The conclusion of 05 is unchanged, except that the excluded filling was already excluded by (U).

**c. Twin edges.** An edge i is twin when μ_p = ν̃_p = t at both points of E_i. Equivalently, row i and column i of the bit matrix are all ones, or every orbit on a base containing i has kind 2.

| graph | twin edges per involution | bit matrix |
|---|---|---|
| Γ₃ | exactly 1 (27 / 27) | symmetric; transitive on the non-twin edges (3 classes of sizes 4, 2, 4) |
| Γ₄ | exactly 1 (81 / 81) | symmetric; transitive on the non-twin edges (classes of sizes 6, 4) |
| Γ′ | 11 = m (3 / 3) | all ones |
| BvLS | 11 = m (243 / 243) | all ones |
| Paley(9) | 2 = m (9 / 9) | all ones |

Answer to the question as updated (twin_e0 ended `s UNKNOWN` after 1 h and 823901 conflicts, so twin on one edge is undecided at k = 14):

- "At most one twin edge" holds for every involution of Γ₃ and Γ₄, each of which has exactly one twin edge.
- **It is not k-general.** BvLS (k = 22) and Paley(9) (k = 4) have m twin edges at every involution, and so does Γ′ at its 3 involutions. The k = 14 fact PROVED at CNF scope, that edges 0 and 1 are not both twin, is false at k = 4 and at k = 22. Any proof of it must use k = 14, as `noTwin` does.
- A k-general statement that every control satisfies (363 involutions) is: **the number of twin edges is 1 or m.** It splits into (i) every involution has at least one twin edge, and (ii) two twin edges force all edges twin. Both are unproved, and the evidence is weak: five graphs, of which the four with k = 22 are 3-fold covers of the Brouwer–Haemers graph (DjS README), a narrow family. At k = 14:
  - (ii) together with `noTwin` would give "at most one twin edge", which agrees with the CNF result;
  - (i) together with a refutation of twin on one edge would give hZ2.

  That makes (i) the statement worth testing next. A k = 14 search for a quotient with no twin edge is a different CNF from twin_e0. I have not built it.

Hand derivation attempted, and what it gives:
1. Edge i is twin iff every orbit over {i, j}, for all j, is of kind 2. This follows from the partner-type formula of docs/hZ2_twin.md §2.
2. For a kind-2 orbit o and its mate, (U) gives c = 0, so their B-supports are disjoint, each of size k − 4, inside the (m−2)(m−3) orbits on bases disjoint from base(o). Hence 2(k−4) ≤ (m−2)(m−3), that is 4(m−2) ≤ (m−2)(m−3), with **equality exactly at m = 7**. At k = 14 the supports partition the disjoint orbits. At k = 22, 36 of the 72 are covered.
3. If edges i and j are both twin, the 4m − 6 orbits on bases meeting {i, j} are all of kind 2: 22 of 42 at k = 14. At k = 14 each pair of them on disjoint bases has the crossed pattern, by 2.

I found no k-general argument for (i) or (ii). Step 2 is the only k = 14-specific rigidity in this chain. It is the count `noTwin` uses, and Γ₄ shows that it fails at k = 22: there, two mate-partner pairs on disjoint bases also occur with 0 or 1 cross entries (972 and 22842 occurrences). A hand proof that two twin edges are impossible at k = 14 would therefore have to rest on step 2. The certified refutation has a core of 201688 clauses, so a short proof is not to be expected. This is a direction, not a result.

## Side findings

**`proofs/borcherds_lattices/audit_report.md` states the wrong dimension for the σ-odd part of E(−4).** The file is in the main checkout `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`, branch `feat/ht6-closure`. Line 13 is also in the committed version (def210b); the working copy has further uncommitted edits. I have not edited it. The lines:

```
12: 24-dimensional unimodular lattices. In the eigenspace E(-4) of dimension 44, the sigma-odd
13: subspace E(-4)_- has dimension exactly 24. Any integer-valued eigenfunction phi in {0, +/-1}^99
24:    - Norm > 20 (h > 10): Proved impossible by the 24-dimensional rank constraint of E(-4)_-
114: - In the 24-dimensional unimodular lattice embedding, the eigenspace E(-4)_- has rank 24.
```

Derivation of the correct value. Let σ be an involution of srg(99,14,1,2) with α₀ = #Fix = 1 and α₁ = #{x : x ~ σx} = 14 (`InvolutionFixed.conway_involution_fixed`, `Z2Block.alpha1_eq_14`). Let χ_θ be the trace of σ on the eigenspace of A for θ.
- On the whole space, tr σ = α₀ = 1 = χ₁₄ + χ₃ + χ₋₄, with χ₁₄ = 1.
- tr(Aσ) = α₁ = 14 = 14·1 + 3χ₃ − 4χ₋₄.

So χ₃ + χ₋₄ = 0 and 3χ₃ − 4χ₋₄ = 0, which give χ₃ = χ₋₄ = 0. The σ-odd part of an eigenspace of dimension f has dimension (f − χ)/2. So dim E(−4)₋ = (44 − 0)/2 = **22**, and dim E(3)₋ = 27. This agrees with Djematene's order-2 manuscript §3: the signed quotient S on the 49 odd orbits has spectrum 3²⁷, (−4)²², and the frame has rank 22. The lattice there has rank 24 only after two orthogonal norm-7 vectors are glued on (its Theorem R).

Suggested fix: on line 13, "has dimension exactly 22"; on lines 24 and 114, separate the 22-dimensional E(−4)₋ from the rank-24 unimodular lattice that contains its frame. I did not check whether the lattice arguments elsewhere in that report rely on the wrong number.
