# hZ2 in block form: hand analysis of a flip-invariant residual

Date: 2026-10-17. Scope: hypothesis hZ2 of `Conway/GrandClassification.lean` (no involution of a
Conway 99-graph). Outcome: a reduction and a set of forced identities. **No contradiction was
found.** The positive controls in §5 show that none of the identities below can give one
by itself.

States, following AGENTS.md:
- **PROVED (choice-free):** a Lean theorem with `#print axioms` ⊆ [propext, Quot.sound].
- **Hand-derived:** a written argument below, not formalized. This is PENDING in Lean.
- **EXPLORED:** checked numerically on the positive controls by
  `scripts/z2_bvls_positive_control.py`.

## 1. The block form (PROVED, choice-free)

`Conway/Z2Block.lean`, with `GrandClassification.noInvolutionOneFixed_iff_block`:

- **The fixed vertex.** A nontrivial involution t fixes exactly one vertex a
  (`conway_involution_fixed`).
- **α₁ = 14** (`alpha1_eq_14`): x ~ t x if and only if x ~ a.
- **t on N(a)** (`t_swaps`): t swaps the two ends of each of the 7 matching edges of N(a).
- **t is fixed in the block labelling.** In any labelling rooted at a, with
  A(σ i, σ j) = block_A X(i, j), we have t ∘ σ = σ ∘ tau0 (`t_comm`):
  - the root is fixed;
  - a neighbour u goes to its twin u′ (`tw14`);
  - the far vertex labelled by the pair {p, q} goes to the one labelled {p′, q′} (`flip84`).
- **The equivalence.** hZ2 holds if and only if no residual X : Matrix 84 84 with
  `ConwayAdj (block_A X)` is `flip84`-invariant.

Notation below:
- **N:** the 14 points; i⁰ and i¹ are the ends of matching edge Eᵢ, for i = 1..7.
- **Δ:** the 84 pairs {p, q} with p, q in different edges.
- **τ:** `flip84`, acting on Δ by {p, q} ↦ {p′, q′}.
- **X:** the adjacency on Δ.

## 2. Orbits

τ has no fixed point on Δ, since p′ ∉ {p, q}. So Δ has 42 orbits.

For an edge-pair {i, j} of K₇, the four pairs {iᵅ, jᵝ} form two orbits:
- {i⁰j⁰, i¹j¹};
- {i⁰j¹, i¹j⁰}.

So the orbits are indexed by 21 edge-pairs × 2. Write e(O) for the edge-pair of an orbit O, and
M(O, O′) = |e(O) ∩ e(O′)| ∈ {0, 1, 2}.

The symmetries of the block form that commute with τ are W(B₇) = 2⁷ ⋊ S₇: permute the 7
edges, and swap the two ends inside any edge. τ itself is the central element −1. This group
is the residual symmetry available for any later normal form.

## 3. Local facts (EXPLORED on both controls; 3.1 and 3.3 PROVED in Lean)

Fact 3.1 and the first two sentences of fact 3.3 are PROVED (choice-free) in block form in
`Conway/Z2Partner.lean`: `X_self_flip` and `partner` (existence and uniqueness of the partner
orbit). That O ↦ O* is an involution follows in one line (y and τy are the common neighbours
of w and τw), but it is not stated in Lean. The other facts are hand-derived.

Let y = {p, q} ∈ Δ.

1. **y ≁ τy.** Only vertices of N are adjacent to their image (α₁ = 14).
   - Directly: y and τy have no common neighbour in N ∪ {a}.
   - If y ~ τy, its unique common neighbour w would satisfy τw = w, which is impossible on Δ.
2. **Incidence counts.** For each point v, let c_y(v) = #{z ∈ Δ : v ∈ z, z ~ y}. Then:
   - c_y(v) = 1 for v ∈ {p, q, p′, q′};
   - c_y(v) = 2 for the other 10 points.

   The first case uses λ = 1 when v ∈ y. When v is a twin of a point of y, it uses μ = 2,
   with the twin as one of the two common neighbours. The other points use μ = 2 directly.
3. **Partner pairing.** The two common neighbours of y and τy are {w, τw}, a single orbit
   O*. This follows from μ = 2 and fact 1: no common neighbour lies in N ∪ {a}, and the set
   of common neighbours is τ-invariant. The map O ↦ O* is a fixed-point-free involution on
   the 42 orbits: 21 partner pairs. Each pair gives an induced 4-cycle {y, τy, w, τw}.
4. **Quadrangles.** Every non-edge lies in exactly one induced quadrangle, and there are
   2079 quadrangles. Exactly 21 of them are τ-invariant, namely the partner 4-cycles. A
   reflection-type invariant quadrangle would need two edges inside N that join different
   matching edges. This agrees with 2079 being odd.
5. **Triangles.** There are 231 triangles:
   - 7 contain a;
   - 84 have the form {p, y, z} with y ∩ z = {p};
   - 140 lie inside Δ, falling into 70 τ-orbits.

   Each point p has 12 Δ-neighbours, perfectly matched into 6 such triangles.

## 4. The 42-vertex reduction (hand-derived; EXPLORED on both controls)

Fix a representative y_O in each orbit. X commutes with τ, so R^Δ splits into τ-even and
τ-odd parts.

- **τ-even part.** X acts as the orbit quotient Q, where Q[O, O′] is the number of
  neighbours of y_O in O′. Entries lie in {0, 1, 2} and Q[O, O] = 0.
- **τ-odd part.** X acts as the signed matrix Σ, where Σ[O, O′] = +1 if y_O ~ y_O′, −1 if
  y_O ~ τy_O′, and 0 otherwise. A partner pair contributes 0 to Σ.

Write Q = Q₁ + 2P, where P is the partner permutation matrix and Q₁ is a 0/1 matrix with
10 ones per row. Then Σ is Q₁ with signs. The conditions of `ConwayAdj (block_A X)` become:

| | equation | meaning |
|---|---|---|
| (U) | Q² + Q = 12 I + 4 J − M | even part of X² + X = 10 I + 2 J − S |
| (Ue) | Σ_{O′ : v ∈ e(O′)} Q[O, O′] = 4 − 2·[v ∈ e(O)] for every edge index v = 1..7 | even part of the N–Δ rows |
| (S) | Σ² + Σ = 12 I − G | odd part |
| (So) | Σ gᵢ = 0 for i = 1..7 | odd part of the N–Δ rows |

Definitions used in the table:
- S is the "share a point" graph on Δ. It is the line graph of the cocktail-party graph
  CP(7), with spectrum 22¹, 10⁷, 8⁶, (−2)⁷⁰.
- gᵢ(O) = ±1 according to which end of Eᵢ lies in y_O, and 0 if i ∉ e(O).
- G = Σᵢ gᵢ gᵢᵀ = 12 Π₀, where Π₀ is the projector onto span{gᵢ}.

Conversely, any (P, Q₁, signs) satisfying (U), (Ue), (S) and (So) rebuilds a
flip-invariant X with `ConwayAdj (block_A X)`. So:

> **hZ2 ⟺ no partner matching P, 10-regular graph Q₁ disjoint from P, and signing of Q₁ on
> the 42 orbits satisfies (U), (Ue), (S), (So).**

The diagonal of (U) reads Σ_O′ Q[O, O′]² = 14 with row sum 12. This forces exactly one entry 2
per row, the partner.

### Forced spectra (k = 14)

1. **X:** 12¹, 0⁷, (−2)⁶, 3⁴⁰, (−4)³⁰.
   - S commutes with X, so X acts on the S-eigenspaces 10⁷, 8⁶, (−2)⁷⁰ with eigenvalue pairs
     {0, −1}, {1, −2}, {3, −4} respectively.
   - tr X = 0, tr X² = 1008 and tr X³ = 6·140 then leave only the solution above. No
     involution is needed for this step.
2. **Characters of τ on these eigenspaces.**
   - τ = −1 on the S-10 space and +1 on the S-8 space.
   - tr(Xτ) = 0 and tr(X²τ) = 168 give χ₃ = χ₋₄ = 0 on ker B.
3. **Q and Σ.**
   - Q (τ-even): 12¹, (−2)⁶, 3²⁰, (−4)¹⁵.
   - Σ (τ-odd): 0⁷, 3²⁰, (−4)¹⁵. Its kernel is span{gᵢ}.

All multiplicities are integers and all parities agree, so the spectral and character
conditions are consistent.

## 5. Positive controls (EXPLORED)

Run `python3 -I scripts/z2_bvls_positive_control.py`. Two known graphs have λ = 1, μ = 2 and
an involution x ↦ −x fixing only 0:
- Paley(9) = srg(9, 4, 1, 2);
- the Berlekamp–van Lint–Seidel graph srg(243, 22, 1, 2).

In both, the following hold with k in place of 14:
- α₁ = k;
- the partner pairing is a perfect matching, with one entry 2 per row of Q;
- (U), (Ue), (S) and (So);
- the predicted spectra. For BvLS:
  - Q: 20¹, (−2)¹⁰, 4⁵⁵, (−5)⁴⁴;
  - Σ: 0¹¹, 4⁵⁵, (−5)⁴⁴;
  - X: 20¹, 0¹¹, (−2)¹⁰, 4¹¹⁰, (−5)⁸⁸.

Consequence: every fact in §§3–4 that does not use k = 14 is satisfiable. A proof of hZ2
must use arithmetic specific to k = 14 (for example r − s = 7), or a finite search over the
reduced structure. Counting identities derived from λ = 1, μ = 2 alone cannot do it.

## 6. What was not obtained

- **No counting contradiction.**
- **No reduction of the partner pairing to one global pattern.** The partner type
  M(O, O*) ∈ {0, 1, 2} is chosen per partner pair (21 choices). §7 splits on the partner of
  one orbit only.
  - In both controls every partner lies over the same edge-pair (type 2). This is the "twin"
    property {p, u} ~ {p, u′}.
  - In an abelian Cayley graph it is automatic, since (p + u) − (p − u) = 2u = −u ∈ S.
  - For k = 14 it was **not** derived. Whether type 2 is forced is an open sub-question. If
    it is, it would fix P completely, up to the parity choice per edge-pair.

## 7. A split of hZ2 into three cases (PROVED, choice-free)

The split is a Lean theorem: `Z2Block.noInvolution_iff_three_cases` in `Conway/Z2Cases.lean`,
restated as `GrandClassification.noInvolutionOneFixed_iff_three_cases`, with axioms
[propext, Quot.sound].
- `relabel`: matching-preserving relabellings keep `ConwayAdj (block_A ·)` and
  `flip84`-invariance.
- `three_cases`: every residual relabels into one of the three cases. The 84 normalizing
  permutations are data, checked in the kernel by `z_check`.

In Lean indexing, y₀ = {0, 2} and the normal partners are {0, 3}, {0, 4} and {4, 6}. These are
{1⁰, 2¹}, {1⁰, 3⁰} and {3⁰, 4⁰} in the edge notation below. The stabilizer computation
(`scripts/z2_partner_cases.py`) shows the three cases are pairwise inequivalent; Lean does not
need that fact.

**Symmetry.** W(B₇) acts on `flip84`-invariant residuals. Let π be a permutation of the 14
points that maps matching edges to matching edges. Then:
- π preserves the 7K₂ block M and the incidence block B;
- relabelling the root, the neighbours by π, and the far vertices by the induced map on pairs
  sends `block_A X` to `block_A X′`, which is again Conway;
- π commutes with the twin map, so X′ is again `flip84`-invariant.

Exact computation (`python3 -I scripts/z2_partner_cases.py`, all 645120 elements):
- W(B₇) is transitive on the 42 orbits;
- the stabilizer of O₀ = {1⁰2⁰, 1¹2¹} has order 15360;
- its orbits on the other 41 orbits have sizes 1, 20 and 20, and are exactly the orbits sharing
  2, 1 and 0 edges with the edge-pair {1, 2}.

**The split.** Since the partner O₀* exists and is unique (`partner`), every counterexample to
hZ2 can be relabelled into exactly one of three cases:

| case | normalized partner O₀* | what it forces at y = {1⁰, 2⁰} |
|---|---|---|
| (a) type 2 | {1⁰2¹, 1¹2⁰} | both twin bits of {1, 2} are 1 (see below) |
| (b) type 1 | {1⁰3⁰, 1¹3¹} | y's star-partner at 1⁰ is {1⁰, 3⁰}; y's unique neighbour through 1¹ is {1¹, 3¹} |
| (c) type 0 | {3⁰4⁰, 3¹4¹} | y ~ {3⁰,4⁰}, {3¹,4¹}; both edges are disjoint-type and lie in Δ-triangles |

So hZ2 holds if and only if none of the three normalized cases admits a `flip84`-invariant
Conway residual.

**Twin bits.** The case is read off local data. For an ordered edge-pair (i → j) and p ∈ Eᵢ,
let a(i→j) = 1 if {p, j⁰} ~ {p, j¹}. By τ, this does not depend on which p ∈ Eᵢ is chosen.
- The partner of an orbit over {i, j} is the other orbit over {i, j} (type 2) exactly when
  a(i→j) = a(j→i) = 1. So case (a) means both bits of {1, 2} are 1, and cases (b), (c) mean at
  least one is 0.
- For each i, the number of j with a(i→j) = 0 is never exactly 1. In star(p), the elements
  over the non-twin edges are matched among themselves; a single non-twin edge would have to
  be matched with itself, which is a twin pair.
- With A = Σ a(i→j), the Δ-edges split by |e(y) ∩ e(z)| into 2A (type 2), 168 − 4A (type 1)
  and 336 + 2A (type 0), and 84 = 2A + (84 − 2A) meeting edges. These identities hold for
  every A, so counting does not fix A.

**Case (a) in more detail.** Let F = {y, z, τy, τz} be the four pairs over {1, 2}. The 40 pairs
avoiding E₁ ∪ E₂ are partitioned into the four 10-sets R(f) = N(f) ∩ Δ′, for f ∈ F. These are
pairwise disjoint because any two members of F are either adjacent (λ = 1, common neighbour
in N) or τ-mates whose partner orbit is inside F. Each R(f) covers each of the 10 points of
E₃..E₇ exactly twice. So the R(f) form a τ-symmetric 2-factorization of the cocktail-party
graph CP(5), and each R(f) induces a perfect matching (5 Δ-triangles through f).

**Positive controls.** In Paley(9) and BvLS(243) every orbit is in case (a): all twin bits are
1. Cases (b) and (c) have no known model, and no contradiction was derived for any case.

## 7b. What the three cases mean locally (hand-derived)

Fix a point p ∈ Eᵢ. Its star(p) holds the 12 far vertices {p, v}. Two fixed-point-free
involutions of the 12 points v ∉ Eᵢ describe the local structure:

- **μ_p:** {p, v} ~ {p, μ_p(v)}. Each element of star(p) has exactly one neighbour in star(p),
  since c(p) = 1.
- **ν̃_p:** each element of star(p) has exactly one neighbour in star(p′), since c(p′) = 1.
  Write this neighbour as {p′, ν̃_p(v)′}.
  - Applying τ to the edge {p, v} ~ {p′, ν̃_p(v)′} shows that ν̃_p is an involution.
  - ν̃_p(v) ≠ v, since y ≁ τy.

The twin bits are read off these maps: a(i→j) = 1 iff μ_p(u) = u′, and a(j→i) = 1 iff
ν̃_p(u) = u′, for u ∈ Eⱼ. The partner orbit of y = {p, u} meets star(p) iff μ_p(u) = ν̃_p(u).
The common vertex is then {p, μ_p(u)}, adjacent to y by μ_p and to τy by ν̃_p.

Hence the partner type M(O_y, O_y*) is [μ_p(u) = ν̃_p(u)] + [μ_u(p) = ν̃_u(p)]. Both terms hold
only when μ_p(u) = ν̃_p(u) = u′ and μ_u(p) = ν̃_u(p) = p′, because the partner orbit has just
two vertices. The cases of §7, read at y₀ = {1⁰, 2⁰}:

- **(a)** μ and ν̃ agree at y₀ from both sides, with value the twin.
- **(b)** they agree from exactly one side, at a point of a third edge.
- **(c)** they agree from neither side.

Agreements come in pairs v ↔ μ_p(v), so |{v : μ_p(v) = ν̃_p(v)}| is even. The twin property
holds iff μ_p = ν̃_p = the twin map for every p; it is what both controls satisfy. Proving or
refuting it for k = 14 would decide cases (b) and (c). Neither was achieved.

## 7c. The twin question, reformulated (hand-derived)

The twin property at the root a reads: for any two non-adjacent neighbours p, u of a, the far
vertex of {p, u} is adjacent to the far vertex of {p, u′}. The involution does not appear in
this statement. It is a local regularity of the graph at a. In an abelian Cayley graph with
connection set S = −S it holds at every vertex: the far vertices are p + u and p − u, and their
difference is 2u = −u ∈ S (both controls have this form). So the twin property says that a 99-graph
looks "locally Cayley" at the fixed vertex. Nothing derived from λ = 1, μ = 2 and τ forces
it. The relations found are:
- μ_{p′} = t μ_p t and ν̃_{p′} = t ν̃_p t, where t is the twin map;
- {p, ν̃_p(v)} ~ τ{p, v};
- agreements come in pairs.

None of them ties μ_p to ν̃_p. No proof or refutation was found. The second-level SAT subcases of
§8 now test cases 1 and 0 directly (Z2_c1_*, Z2_c0_*).

## 8. Suggested next steps

1. **Lean.** Facts 3.1 and 3.3 are done (`Conway/Z2Partner.lean`). Still to formalize: the
   incidence counts 3.2 and the reduction of §4 (X ≅ Q ⊕ Σ and the equations (U), (Ue), (S),
   (So)). This is the bridge any certified computation needs.
2. **Hand.** Attempt the twin question of §6: is {p, u} ~ {p, u′} forced for k = 14? A proof
   would collapse P. A counterexample structure would show the controls are misleading.
3. **Lean, after §7.** Done: `Conway/Z2Cases.lean`. The next refinement is to normalize a
   second orbit inside each case with the stabilizer (order 15360), the same way.
4. **When SAT is allowed.** Export (U), (Ue), (S), (So) as a CNF from Lean, with the three
   normalized cases as unit clauses. The search space is 42
   vertices, 10-regular, with signs: much smaller than the 84×84 residual.
