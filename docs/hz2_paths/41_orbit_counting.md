# Path 41. Orbit counting for an involution (prompt 34)

Date: 2026-10-31. Status of hZ2: **PENDING**. No Lean, no SAT solver, no ssh. Nothing here uses odd eigenlattices, discriminant groups, 7-adic or det-N arguments, tight frames, or lattice embeddings.

A hand derivation is a **hand proof (PENDING formalization)**. Paley(9) was enumerated directly (9 vertices). BvLS, Γ₃ and Γ₄ were not counted in this note: prompt 35 owns those tables. Every identity below is **unchecked** on those three graphs.

## Short answer

Three families were counted. None of them forces |K| ≥ 4, the parity of |K|, N_W ≡ 0 (mod 4), or a_s ≡ 0 (mod 4).

1. **Induced hexagons.** Reimbayev's identity is H = H₀ + n₃ with coefficient 1 (arXiv:2409.10620, the display before Theorem 2). H₀ is a parameter. n₃ is not. The t-fixed hexagons are the k(k−2)/4 hexagons built on one far orbit, plus a remainder D on three far orbits. D and n₃ are not functions of K, so the congruence does not see K, N_W, or a_s.
2. **Grids, weighted by the intersection with N(a).** The t-fixed grids are the |K| grids through a (note 22 §1.2). At k ∈ {4, 14} every other grid meets N(a) in exactly one vertex, and those grids pair under t. The resulting congruence is #grids ≡ |K| (mod 2). The same parameters do not fix #grids: the five control graphs have five different grid counts (note 22 §1.4). The congruence cannot be evaluated.
3. **Induced pentagons (chosen because the count is a parameter and the order is odd).** p₅ = nk(k−2)(k−4)/5, and p₅ ≡ 0 (mod 16) for every parameter in the family. A t-fixed induced pentagon would have to contain a and a chord. There are none. The congruence is 0 ≡ 0.

The same method on triangles, edges, and induced quadrilaterals produces congruences that hold for every such involution and do not mention K. On quadrilaterals the mod-4 refinement is visible and still empty: at k = 14 one has 2079 ≡ 3 (mod 4) and 21 fixed copies ≡ 1 (mod 4), so the number of free orbits is odd, which an involution allows.

## 0. Notation

Γ is an srg(n, k, 1, 2), so n = (k² + 2)/2 and k is even. Write m = k/2. Every vertex lies on m triangles, and its neighbourhood is a matching of m edges. The counts below are hand proofs from λ = 1 and μ = 2 unless a citation says otherwise.

t is an involution with Fix(t) = {a}. It fixes each of the m lines through a and swaps the two other vertices of the line. An edge {x, tx} exists exactly when x is adjacent to a. The far vertices, those not equal to a and not adjacent to a, number k(k−2)/2 and fall into k(k−2)/4 orbits of size 2. K is the graph on the m lines whose edges are the kind-2 pairs (note 22 §1.2).

Burnside for ⟨t⟩ is |F| ≡ |Fix_t(F)| (mod 2). It does not give mod 4. The number of free orbits is (|F| − |Fix|)/2, and that integer may be odd.

## 1. Induced hexagons

### 1.1 The parameter defect

Read from Reimbayev, arXiv:2409.10620, the identity displayed immediately before Theorem 2. It was not re-derived here. The elimination that produces it runs through the coefficient c₆ of the characteristic polynomial and a census of 6-vertex graphs; that arithmetic was not repeated.

The number of induced 6-cycles is

H = H₀ + n₃,  H₀ = n k (k−2)(2k² − 21k + 53)/12,

so the coefficient in the prompt is c = 1. Here n₃ is his number of induced copies of graph 3: two triangles joined by exactly two edges. Graph 1 is the triangular prism K₃□K₂ (two triangles joined by three edges), and his (6) is

3 n₁ + n₃ = n k (k−2)/4.

The conclusion of the paper identifies n₃ = 0 with Makhnev's condition (*). Both n₁ and n₃ are nonnegative and are not fixed by (n, k). The graphs srg(243, 22, 1, 2) already show that one parameter set supports more than one value of a 6-vertex count of this kind: BvLS meets the hexagon lower bound in Reimbayev's check, and Γ′ violates (*) (note 08, DjS). So H is not a determined count.

Numerical values of the parameter term:

| k | n | H₀ | H₀ mod 4 |
|---|---|---|---|
| 4 | 9 | 6 | 2 |
| 14 | 99 | 209286 | 2 |
| 22 | 243 | 4980690 | 2 |

Paley(9) has n₃ = 0 and exactly 6 induced hexagons (enumeration below). That checks H₀ at k = 4. It does not check the coefficient of n₃, because that term is zero.

### 1.2 The t-fixed hexagons

An induced C₆ has six vertices. t preserves its vertex set only if it acts on those six points. A fixed vertex of that action would be fixed by t in Γ, hence equal to a. The remaining five points cannot carry a fixed-point-free involution, and an involution of a 5-set fixes a point. So a lies on no t-invariant induced hexagon, and t acts as three disjoint transpositions.

Aut(C₆) is the dihedral group of order 12. Its fixed-point-free involutions are the half-turn and the three reflections in the midpoints of opposite edges.

**Type E (edge reflection).** Two opposite edges of the hexagon are orbits {x, tx}, hence matching edges of N(a). The third orbit is a far orbit {y, ty}, the opposite pair of the hexagon.

Conversely, every far orbit arises this way. A far vertex y has exactly two neighbours in N(a), because y ≁ a and μ = 2, and those two neighbours lie on two distinct lines: one line of N(a) is a matching edge, and y cannot meet both of its ends (λ = 1). Let the neighbours be p and q, on lines {p, p′} and {q, q′}. Then ty is adjacent to p′ and to q′. The six vertices {p, p′, q, q′, y, ty} induce a 6-cycle

p — y — q — q′ — ty — p′ — p.

The edges are the two matching edges and the four edges from {y, ty} into N(a). There is no other edge among the six: distinct matching edges of N(a) do not meet, and y ≁ ty. So the induced subgraph is C₆, and t acts as the edge reflection. Distinct far orbits give distinct hexagons, because the far orbit is the unique non-edge orbit in the set.

Thus there are exactly k(k−2)/4 hexagons of type E. The count does not depend on K. At k = 14 it is 42 ≡ 2 (mod 4). At k = 4 it is 2, and the enumeration finds those two and no others.

**Type D (half-turn).** All three orbits are diameters, hence far orbits, and the six vertices induce a C₆ on which t is rotation by 180°. Let D be the number of such hexagons. Nothing above expresses D through K, through N_W, or through a_s. A grid through a has only four far vertices, so it contains no type D hexagon.

### 1.3 The congruence

H₀ + n₃ ≡ k(k−2)/4 + D (mod 2).

At k = 14 both H₀ and k(k−2)/4 are even, so the congruence is n₃ ≡ D (mod 2). Both sides count global configurations (failures of (*) on the one hand, half-turn hexagons on three far orbits on the other). Neither side is a function of the star at a.

k = 14 enters H₀ only as the substitution k = 14. It does not enter the classification of fixed hexagons. The same classification holds at k = 4 and at k = 22.

**Verdict: silent.** The congruence does not constrain |K|, N_W, or a_s.

### 1.4 Paley(9)

The graph is K₃□K₃ on ℤ₃², with t(r, c) = (−r, −c) and a = (0, 0). Direct enumeration: 6 induced hexagons, 2 of them t-invariant, namely the two type E hexagons on the two far orbits. So D = 0, n₃ = 0, and 6 ≡ 2 (mod 2). This is one control. The three graphs on 243 vertices were not enumerated.

## 2. Grids, weighted by the meeting with the lines through a

### 2.1 What is determined

The number of induced copies of K₃□K₃ is not a parameter. Note 22 §1.4 records the census

| graph | k | grids |
|---|---|---|
| Paley(9) | 4 | 1 |
| Γ′ | 22 | 405 |
| Γ₃ | 22 | 621 |
| Γ₄ | 22 | 837 |
| BvLS | 22 | 1485 |

Four graphs with the same parameters (k = 22) have four different values. No identity of the form "number of grids = a polynomial in k" holds for the family. In particular the expression nk(k−2)/72, which equals 1 at k = 4 and 1485 at k = 22, is the count for those two graphs and is not a general formula. It was not proved here.

Reimbayev's n₃ is the defect from (*). It is a count of 6-vertex configurations, not a count of grids. Closing it would not by itself evaluate the grid count.

### 2.2 How a grid meets {a} ∪ N(a)

Let H be an induced K₃□K₃.

If t(H) = H, then H contains a fixed vertex. The only choice is a. A grid through a contains exactly two lines through a, and those pairs are exactly the edges of K (note 22 §1.2). So the t-invariant grids are |K| in number, each of weight 2 if the weight is the number of lines through a contained in H.

If a ∉ H, note 22 G1 (k-general) gives |N(a) ∩ H| ≤ 1. There is no grid that contains a line through a without containing a, so the weight "number of lines through a" is 2 on the |K| grids and 0 on the others. The weighted sum is 2|K|, which is the definition of |K| written twice. It is not an independent count.

At k ∈ {4, 14}, note 22 G3 says every vertex outside H has exactly one neighbour in H. The factor is (k − 14) in the count of vertices with no neighbour. Thus, at these two degrees, a ∉ H implies |N(a) ∩ H| = 1. Every grid meets {a} ∪ N(a), and the grids that miss a each have a unique foot in N(a).

t swaps the two ends of the line through that foot, and t fixes no such grid. The grids with a foot therefore pair. If γ_i is the number of t-orbits whose foot lies on line i, then at k ∈ {4, 14}

#grids = |K| + 2 Σ_i γ_i.

### 2.3 The congruence

In every degree, #grids ≡ |K| (mod 2), because the grids that miss a pair under t. This is note 22 §1.2. At k ∈ {4, 14} the same congruence is the display above.

It does not constrain |K|. The left side is not known, and §2.1 shows it is not a parameter. The integers γ_i are not known either. Their sum may be odd, in which case #grids ≡ |K| + 2 (mod 4), or even. No second pairing makes Σ γ_i even.

The quantity N_W is a count of far orbits at one anchor whose anchor-sets meet (note 37 §9.1). A foot in N(a) is a vertex of a grid, not that intersection. The out-degree a_s (note 37 §10) does not appear.

k = 14 enters only in G3, through (k − 14), which deletes the grids with no foot. The congruence mod 2 is already true without that deletion. The deletion does not change the parity.

On the k = 22 controls, G3 fails for every grid (note 22 §1.4: 72 vertices of h = 0 on each grid). So "every grid has a foot in N(a)" is a k ∈ {4, 14} statement. It is expected to have exceptions at k = 22. Those exceptions were not counted here.

**Verdict: silent.**

### 2.4 Paley(9)

One grid, namely the whole graph. It contains a, so |K| = 1, the foot-count γ_i is 0, and 1 ≡ 1 (mod 2). Unchecked on BvLS, Γ₃, Γ₄, beyond the census already in note 22.

## 3. Induced pentagons

This is the third family. It was chosen because Theorem 1 of Reimbayev gives a count with no defect term, and because a 5-set is odd, so a t-invariant member would have to contain the unique fixed vertex. That is the strongest shape the Burnside test has in this list: one side a parameter, the other side zero.

### 3.1 The count

By Reimbayev, Theorem 1, whose walk count was not repeated,

p₅ = n k (k−2)(k−4)/5.

The proof in the paper is a direct count of closed walks coded 012210, minus two configurations built from quadrilaterals and triangles. The result is an integer for every parameter set of the family.

Write k = 4s or k = 4s + 2. In both cases the product k(k−2)(k−4)(k²+2) carries a factor 16, and the remaining division is by 5. Since p₅ is an integer and 5 does not divide 16,

p₅ ≡ 0 (mod 16).

Checked by the formula, not by listing, at k = 4, 14, 22, 112, 994: the residues are 0. At k = 14, p₅ = 33264 = 16 · 2079.

### 3.2 The t-fixed count

Suppose an induced C₅ is t-invariant. Then t fixes a vertex of it, so a lies on it, and t pairs the other four vertices. The two neighbours of a on the cycle are a t-invariant pair of neighbours of a, hence a matching edge {p, p′} of N(a). That edge is a chord of the cycle: the two neighbours of a vertex of an induced C₅ are not adjacent. So no t-invariant induced pentagon exists.

The argument uses Fix(t) = {a} and λ = 1. It does not use k = 14, and it does not use K.

### 3.3 The congruence

p₅ ≡ 0 (mod 2), and in fact both sides are 0 mod 16. The fixed side is 0 for every K. Nothing about |K|, N_W, or a_s enters.

k = 14 enters only as a substitution into a polynomial that is already divisible by 16.

**Verdict: silent.**

### 3.4 Paley(9)

The enumeration finds 0 induced pentagons. Unchecked on the three graphs of order 243.

## 4. Why the mod-4 refinement does not fire

For any set F on which t acts, |F| = |Fix| + 2b with b the number of free orbits. The step from mod 2 to mod 4 is the parity of b. Nothing in the three families forces that parity, except where the parameter count and the fixed count already determine it, and in those cases the result is an identity.

The quadrilaterals are the clearest example, recorded here so the refinement is not left as a slogan. Every non-edge lies in a unique induced C₄, so

N₄ = n k (k−2)/8.

A t-invariant induced C₄ cannot contain a (an involution of the other three vertices would fix one of them). It is therefore two far orbits with all four cross-edges present. Those are exactly the partner pairs: y ≁ ty, the two common neighbours form one t-orbit, and Q = 2 on that pair. Each of the k(k−2)/4 far orbits has one partner, so

|Fix_t(C₄)| = k(k−2)/8.

Then N₄ = n · |Fix|, and n is odd, so the two sides agree mod 2. At k = 14, N₄ = 2079 ≡ 3 (mod 4) and the fixed count is 21 ≡ 1 (mod 4). Hence b = 1029 is odd. An involution permits an odd number of free orbits. The count does not mention K. The same identity at k = 4 is 9 ≡ 1, with one fixed C₄, which the enumeration confirms.

Triangles give a stronger identity of the same empty kind. The number of triangles is nk/6, and the t-invariant triangles are the m lines through a. For k = 4s + 2 one has nk/6 ≡ m (mod 16). Again no K.

## 5. Table

| family | determined count | t-fixed count | congruence | verdict |
|---|---|---|---|---|
| induced hexagons | no: H = H₀ + n₃, c = 1, n₃ free (elimination not repeated) | k(k−2)/4 + D; D not reduced to K | n₃ ≡ D (mod 2) at k = 14 | silent / unchecked |
| grids, by intersection with N(a) | no: same parameters, different counts at k = 22 | \|K\|, or \|K\| + 2 Σ γ_i at k ∈ {4, 14} | #grids ≡ \|K\| (mod 2) | silent / unchecked |
| induced pentagons | yes: nk(k−2)(k−4)/5 ≡ 0 (mod 16) | 0 | 0 ≡ 0 | silent / unchecked |

Paley(9) agrees with all three fixed counts and with H₀, p₅, and N₄. That agreement is not a check on BvLS, Γ₃, or Γ₄, and it does not test the coefficient of n₃.

## 6. Status

| item | state |
|---|---|
| hZ2 | PENDING |
| \|K\| ≥ 4, parity of \|K\|, N_W ≡ 0 (mod 4), a_s ≡ 0 (mod 4) | not reached; all three families silent |
| c = 1 and the shape of n₃ | read from arXiv:2409.10620; elimination not repeated; unchecked off the equality case |
| type E hexagons, no fixed pentagon, grid foot at k ∈ {4, 14} | hand proof (PENDING formalization); Paley(9) agrees; three controls unchecked |
| #grids ≡ \|K\| (mod 2) | hand proof already in note 22 §1.2; not re-formalized |
| quadrilaterals and triangles mod 2 (and the mod-16 triangle identity) | hand proof (PENDING formalization); silent |

## 7. The prism–kind–hexagon chain (prompt 34b)

The sentence in the header, that BvLS, Γ₃ and Γ₄ were not counted, applies to §§1–6. This section records a later enumeration of prisms and of the four parallel bits on all five control graphs. That enumeration is **EXPLORED**. It is not a hand proof.

Two lines through a vertex x are L = {x, p, p′} and L′ = {x, q, q′}. The parallel bit at p toward L′ is on when g(p, q) ~ g(p, q′), where g(u, v) is the second common neighbour of the non-edge uv. The four bits of the unordered pair are this bit at p, at p′, at q and at q′. Write σ for the number of them that are on. A direction is one ordered pair of lines, read at both of its endpoints. Kind 2 means both directions, all four bits. Kind 1, in the sense of note 22, means exactly one direction and both endpoints of that direction. At a the involution identifies the two endpoints of a line (note 22 §2.2, ODD), so a direction is a single bit. At a general x the two endpoints can disagree, and that is the dependence on p.

On Paley(9), BvLS, Γ₃, Γ₄ and Γ′ every pair has σ ∈ {0, 1, 4}. Every pattern with σ = 2 or σ = 3 is absent, including kind 1. That enumeration is **EXPLORED**. It does not test a Q = 1 base of an involution: the controls have none (note 29 §4). No hand proof that σ = 2 is impossible was found.

N₂(x) is the number of pairs at x with σ = 4, which is the kind-2 count. N₁(x) below is the number with σ = 1, the pairs that witness the dependence on p. It is not the kind-1 count. The kind-1 count is 0 on these five graphs. At the fixed vertex a the endpoint swap forces σ even, so the σ = 1 count is N₁(a) = 0, and N₂(a) = |K|.

### 7.1 Flags and prisms

A flag is a tuple (x, p, L′, M) with the parallel bit on at p, and M = {p, g(p, q), g(p, q′)}.

**Hand proof.** The six vertices L′ ∪ M induce K₃□K₂. The two triangles are L′ and M. They are disjoint. The three edges between them are x—p, q—g(p, q) and q′—g(p, q′). The other six cross pairs are absent. The edge xq already has its unique common neighbour q′, so g(p, q) meets L′ in q only and misses x. The same holds with q′ in place of q. And p meets L′ in x only: a second neighbour would be a second triangle on the edge xp. The induced subgraph is the two triangles plus that matching. At each of the six vertices, the triangle through that vertex and the pillar to the other triangle recover one flag. So the number of flags is 6 n₁.

Checked by enumeration: flags / n₁ = 6 on all five graphs (Paley 36/6, BvLS 53460/8910, Γ₃ 24948/4158, Γ₄ 34020/5670, Γ′ 14580/2430).

### 7.2 Kind 2 is a grid, and prisms sit in at most one

**Hand proof.** σ = 4 means α~β, γ~δ, α~γ and β~δ in the notation above. The nine vertices

```
x   q   q′
p   α   β
p′  γ   δ
```

then carry every row edge and every column edge. The opposite edges of the 4-cycles are absent: α ≁ δ and β ≁ γ, because α ≁ q′ and the two common neighbours of that non-edge are already q and β. The same count kills the other diagonals. So the nine vertices induce K₃□K₃, and N₂(x) is the number of grids through x. Hence Σ_x N₂(x) = 9 · #grids.

Conversely a grid through x has σ = 4 on its row and column: both ends of each line see the parallel matching. 

A prism has three pillars. Each pillar edge lies in a unique triangle of Γ, with third vertex outside the prism. Those three vertices are the only candidates for a third parallel triangle. So a prism lies in at most one grid. A grid contains C(3, 2) = 3 prisms from pairs of rows and 3 from pairs of columns. Therefore

n₁ = 6 · #grids + b,

where b is the number of prisms that do not lie in a grid. Each bare prism contributes six flags, each at a pair with σ = 1, and each grid prism contributes its flags to pairs with σ = 4. Under the observed dichotomy this gives Σ_x N₁(x) = 6b, hence

Σ_x (N₁(x) + 2 N₂(x)) = 6 n₁ − 18 · #grids.

Read with the prompt's kind 1 (the σ = 2 count) in place of this N₁, the same five graphs give kind 1 = 0, so Σ_x (kind 1 + 2 N₂(x)) = 18 · #grids. That quantity is not a function of n₁: the bare prisms contribute flags and do not contribute kind-2 pairs. The identity that does run through n₁ is the one above, and it uses the σ = 1 count. The sum of σ over pairs equals 6 n₁ with no dichotomy. Passing from that sum to N₁ + 2 N₂ uses the dichotomy.

Enumeration, with b = n₁ − 6 · #grids and Σ N₁ = 6b:

| graph | n₁ | #grids | b | Σ N₁ | Σ N₂ |
|---|---|---|---|---|---|
| Paley(9) | 6 | 1 | 0 | 0 | 9 |
| BvLS | 8910 | 1485 | 0 | 0 | 13365 |
| Γ₃ | 4158 | 621 | 432 | 2592 | 5589 |
| Γ₄ | 5670 | 837 | 648 | 3888 | 7533 |
| Γ′ | 2430 | 405 | 0 | 0 | 3645 |

On BvLS, 3 n₁ = n k (k−2)/4, so Reimbayev's (6) gives n₃ = 0, as it should when (*) holds. The same arithmetic on Γ₃ and Γ₄ gives n₃ = 14256 and 9720 if (6) is correct. Those two numbers were not read off an independent hexagon census.

### 7.3 The linear system

Unknowns: n₁, n₃, H, G = #grids, S₁ = Σ_x N₁(x).

| equation | source | state |
|---|---|---|
| 3 n₁ + n₃ = n k (k−2)/4 | Reimbayev (6) | read, not re-derived |
| H = H₀ + n₃ | Reimbayev | read, not re-derived |
| S₁ = 6 n₁ − 36 G | §7.2, using σ ∈ {0, 1, 4} | hand proof of the shape; the dichotomy is EXPLORED |

Three independent equations, five unknowns. **Two are free.** They may be taken to be n₃ and G. Then n₁ = (C − n₃)/3, H = H₀ + n₃, and S₁ = 6 n₁ − 36 G, with C the constant in (6). The inequalities n₃ ≥ 0, n₁ ≥ 6 G ≥ 0 cut a cone. They do not fix a point. None of the three equations uses P^t. The congruence n₁ ≡ 0 (mod 2), which was read off P^t = 2|K|, is withdrawn in §7.4.

### 7.4 Burnside on each member

**Withdrawn (prompt 34c).** The identity P^t = 2|K| is false, and so are the congruences n₁ ≡ 0 (mod 2) and D ≡ 0 (mod 2) that were deduced from it. The argument assumed that if {r, y, z} is the triangle of a t-invariant prism and s is the other N(a)-neighbour of y, then the other N(a)-neighbour of z lies on the line of ts. That is the kind-2 case. It is not the general case. Advisor enumeration (EXPLORED): on Γ₃ every one-fixed-vertex involution has |K| = 23 and P^t = 62; on Γ₄, |K| = 31 and P^t = 86. Of these prisms, 2|K| have the second neighbour of z on the line of ts, and the remaining 16 (Γ₃) and 24 (Γ₄) have it on a third line. The same enumeration confirms (6) on all five controls, with n₃ read as the number of pairs of disjoint lines with exactly two cross edges, and confirms that D is even on all 27 involutions of Γ₃ (D = 612) and all 81 of Γ₄ (D = 636).

**The fixed pillar, which stands.** A t-invariant prism contains no fixed vertex: an involution of the other five vertices would fix a second point. So t swaps the two triangles and fixes one pillar setwise. That pillar is a matching edge {r, tr} of N(a). The other four vertices are far orbits {y, ty} and {z, tz}, the triangle through r is {r, y, z}, and the other two pillars are the crossed edges y—tz and z—ty. The uncrossed edges y—ty and z—tz are absent, because a far vertex is not adjacent to its image.

Write y = f(r, s) and z = f(r, u), so N(y) ∩ N(a) = {r, s} and N(z) ∩ N(a) = {r, u}. The edge yz forces u = μ_r(s). The crossing y ~ tz is then an extra condition. Two cases:

- If u = ts, the crossing is f(r, s) ~ f(tr, s), which holds if and only if μ_s(r) = tr. Both direction bits are on. The two orbits are mates, the pair of lines is kind 2, and the prism is one of the two t-invariant prisms in that grid: the two far rows, or the two far columns. This gives 2|K| prisms. Both t-orbits of edges between the two far orbits have their apex in N(a).
- If u lies on a third line, both t-orbits of edges are present: {yz, ty·tz} has apexes r and tr, and {y·tz, ty·z} is the crossing. The bases share exactly the line of r, so Mq = 1 and Q = 2. In `row_kinds` that is kind 1. The crossing's apex is not in N(a): the only candidates in N(y) ∩ N(a) are r and s, r is not adjacent to tz, and s is adjacent to tz only if u = ts. So exactly one of the two edge orbits has its apex in N(a).

Conversely, an unordered kind-1 partner pair has Mq = 1 and Q = 2, so the bases share one line and both edge orbits exist. The shared line is the fixed pillar of one t-invariant prism, and the edge orbit with apex on that line supplies the two triangles. A kind-0 partner has disjoint bases. An apex in N(a) would lie on both bases, so a kind-0 pair contributes no such prism. A pair of orbits with only one edge orbit present is not a prism: the prism needs the triangle edges and the crossing.

Therefore the advisor's guess is right, and it is the kind-1 count in the repository's sense:

P^t = 2|K| + E,

where E is the number of unordered kind-1 partner pairs, equivalently half the number of kind-1 orbits. E is not the orbit count n_1. A pair with both apexes in N(a) is a grid through a, and those pairs are the kind-2 term 2|K|, not part of E.

Hand proof. It fits the advisor's split: the excess over 2|K| is 16 on Γ₃ and 24 on Γ₄, so those counts are the predicted values of E. On Paley(9) every partner is kind 2, so E = 0 and P^t = 2, which matches the earlier count.

**The other members.** The t-fixed grids are the |K| grids through a (note 22 §1.2). The t-fixed induced hexagons are the type E copies plus D (§1). Copies of Reimbayev's graph 3 fixed by t were not classified. The parity of n₃ used below is taken from H, not from that classification. N₁(a) = 0.

**The chain at k = 14.** Since 2|K| is even, P^t ≡ E (mod 2), and n₁ ≡ P^t, so n₁ ≡ E (mod 2). Reimbayev's (6) with C = 4158 even gives n₁ ≡ n₃ (mod 2). Section 1.3 gives n₃ ≡ D (mod 2) once H = H₀ + n₃, because H₀ and the type E count 42 are both even. Combining,

n₁ ≡ n₃ ≡ D ≡ E (mod 2),

conditional on H = H₀ + n₃. The step n₁ ≡ n₃ also uses (6). That identity is now checked on the five controls (EXPLORED) and is still not re-derived. D ≡ E is not a sum of local Q, S data over the 42 far orbits: D counts half-turn hexagons on three far orbits, and E counts kind-1 pairs.

**Parity of E.** No proved fact in the candidate list forces it.

- Write o₁ for the number of kind-1 far orbits (note 02 calls it n_1; it is not the prism count n₁ of this note). The partner matching forces o₁ even, so E = o₁/2 is an integer. It does not force E even. The census point o₁ = 42, E = 21 (note 02) is an integer solution of the quotient equations with E odd (EXPLORED). Those equations do not force the parity.
- S1 (`sB_oneK`) is the B-count on a kind-2 grid. It does not mention kind-1 pairs.
- Theorem P (`noTwinEdge`) forbids a line that is kind 2 toward every other line. Theorem P′ (`noKDeg3`) is the bound deg K ≤ 2. Both constrain K. Neither counts E.
- `no_twist` forbids one local pattern of μ and ν̃ at a single anchor. It is not a parity of E.

**Verdict.** Unchanged. The corrected congruence has an odd coefficient on E, and E is not determined. Through (6), n₁ is an affine function of the free unknown n₃, so a parity of E would not fix n₁ either. |K| still enters P^t with coefficient 2. Lead 2 stays closed.

## 8. No-go, and the k = 14 saturation

**Claim, as corrected.** Let F be a family of subgraphs whose cardinality is a polynomial expression in k obtained from λ = 1 and μ = 2 alone, and let t fix exactly one vertex. Then |F| ≡ |Fix_t F| (mod 2) is an identity in k. It is implied by the pairing x ↔ tx and by the parameters at a and at a far orbit. It does not cut the anchor system of note 22 §4, and it does not see |K| or N₁(a).

The families with such a polynomial are the edges, the triangles, the induced 4-cycles and the induced 5-cycles. Hexagons, prisms and grids each have a defect (n₃, b, or the grid count itself) and are outside the claim.

| F | \|F\| | Fix_t F | why it is an identity |
|---|---|---|---|
| edges | n k / 2 | m = k/2 | n is odd |
| triangles | n k / 6 | m | §4, for k = 4s+2 the difference is divisible by 16 |
| induced C₄ | n k (k−2)/8 | k(k−2)/8 | partner orbits, one per far orbit; §4 |
| induced C₅ | n k (k−2)(k−4)/5 | 0 | §3, both sides 0 mod 16 |

Each fixed count uses Fix(t) = {a}, the pairing of the other vertices, and λ = 1 or μ = 2. None of them is a row of the one-point system. The phrase "restate that system" in the prompt is too strong: these congruences sit upstream of it and do not reach it. They also do not refine it.

**Where a break was looked for.** The grid congruence has coefficient 1 on |K|. It is not a counterexample to the claim, because #grids is not a polynomial in k (note 22 §1.4, and §7.2 here). The same holds for n₁ and for S₁.

**k = 14.** G3 says that a vertex outside a grid has exactly one neighbour in it. The degree sum Σ h = 9(k−4) is already equal to n−9 when k ∈ {4, 14}, so the saturation restates that sum. It produces

#grids = |K| + (1/2) · (number of footed grids),

and the second term is not a polynomial. It does not evaluate G.

The same count on a prism gives three external apexes, one per pillar, and no further equation. It does not set b = 0. A proof that b = 0 would have to use k = 14: at k = 22 one has b = 432 on Γ₃ and b = 648 on Γ₄. No such proof was found. Counts on 7, 8 or 9 vertices that are linear in #grids stay linear in #grids. They do not become polynomials at k = 14.

**Lead 2 closed.** This does not use the withdrawn identity P^t = 2|K|. The corrected prism congruence is n₁ ≡ E (mod 2), with E the number of kind-1 partner pairs (§7.4). Neither side is determined. No Burnside congruence whose other side is determined has an odd coefficient on |K| or on N₁(a). The two free quantities of §7.3 are n₃ and #grids. Orbit counting does not cut them.

### What the advisor should check on the controls

1. Prism count. On each control, the number n₁ of induced copies of K₃□K₂ equals the table in §7.2, the number of parallel flags is 6 n₁, and n₁ = 6 · #grids + b with b as in that table. This was enumerated once (EXPLORED).
2. **Withdrawn:** P^t = 2|K|. The corrected statement is P^t = 2|K| + E, with E half the number of kind-1 orbits. The advisor's counts give E = 16 on Γ₃ and E = 24 on Γ₄. What remains to check is that those excesses equal the kind-1 partner count from `row_kinds`. Paley(9) has E = 0, so P^t = 2 still holds there.
3. D even on every one-fixed-vertex involution of Γ₃ and Γ₄: confirmed by the advisor (D = 612 and D = 636). The k = 14 congruence is the weaker statement D ≡ E (mod 2), conditional on H = H₀ + n₃.


**Advisor check, 2026-10-31 (EXPLORED).** On every one-fixed-vertex involution, the partner pairs {y, ty}, {z, tz} were classified by how many of their two edge orbits have the triangle apex in N(a). The direct count did not go through `row_kinds`.

| graph | involutions | 0 apexes | 1 apex | 2 apexes |
|---|---|---|---|---|
| Γ₃ | 27 | 16 | 16 | 23 |
| Γ₄ | 81 | 0 | 24 | 31 |

The 2-apex count equals |K|, and the 1-apex count equals the excess P^t − 2|K|. So P^t = 2|K| + E holds on both graphs, with E the number of 1-apex partner pairs. Item 2 is checked. The 243-vertex controls do not test the k = 14 chain.
