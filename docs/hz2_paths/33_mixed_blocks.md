# Path 33. Orientation laws at anchors with mixed blocks

Task T3 (`mixed-math`), 2026-10-29, worktree `.worktrees/hz2-cubes`, branch
feat/hz2-cube-and-conquer. This note continues note 29 §2.8. Notation is that of notes 25, 28 and 29.
- t is the involution and a its fixed point; E_e = {p, p'} is the edge e of N(a), and x' = x^1.
- μ_p(x) = y iff {p, x} ~ {p, y}, and ν̃_p(x) = y iff {p, x} ~ {p', y'}.
- tA(e, s) ⟺ μ_p is twin on E_s ⟺ ν̃_x is twin on E_e (x ∈ E_s).
- O_e, I_e, K_e, A_e, B_e, Z_e, κ_e, z_e, a_e = |A_e| and blocks are as in note 29 §1.
- A block is **mixed** if it contains a Z-edge and a Q = 1 edge.

## Short answer

- **No new law.** I found no law for the three configurations that note 29 §2.8 leaves free:
  - z_e = 1 with z in a 4-, 5- or 6-block;
  - z_e = 2 not a closed pair;
  - κ_e = 1, z_e = 0.
- **Why.** The census predicate of note 29 §3.2 is unchanged, and so is the count: 930 of 332,682
  (K, L) classes are excluded (EXPLORED, Python).
- **The reason is structural (§1–§4).** Inside a mixed block β, the star maps μ_p and ν̃_p
  decompose the points of β into paths and cycles (§1). Then |β ∩ A| = P_AA + P_AB/2. Every
  present tool is blind to this quantity:
  - the k = 14 inputs `noBlockUnion3`, `blockLaw` and BU1/BU2 only see which edge sets are closed;
  - the own-bit and BP constraints see Q but not the direction of a Q = 1 base;
  - `lemma2B`, `lemma2B'`, `cp_agree` and `excl` act only on Z-cycles or on closed pairs.
- **The two-anchor coupling along a Z-base (lead 2)** carries the same blindness (§3).
- **Lead 3 (κ_e = 1, z_e = 0).** "Source" (O_e = all six) is μ_p = t, and "sink" (I_e = all six)
  is μ_x(p) = p' for all twelve x off E_e (§4).
  - Every present law is invariant under reversing all orientations. So no present law can
    separate sources from sinks.
  - The graph equations themselves are not reversal-invariant (μ-edges lie on triangles through a
    point of N(a), ν̃-edges do not). A source/sink law is therefore not excluded a priori. I did
    not find one.
- **Follow-up pass (§4.4).** The vertex equations that do see the direction are the μ = 2 counts
  for the pairs ({p, x}, {p, x'}) (O-side) and ({p, x}, {p', x}) (I-side).
  - Summed into the collision count C(e) = Σ_{v ∈ W} Σ_s C(m_s(v), 2), the two sides enter with
    equal weight 6, so C(e) = 10(6 − κ_e) + 6z_e − 2τ_e − ζ_e (k-general) does not see the
    direction of any Q = 1 base.
  - The block law sees only block sums of m_s(v), so it cannot separate source from sink.
  - The nine counts hold on all 363 controls, but the controls have no Q = 1 base, so the
    direction-sensitive terms are untested there.
- **"6 at too many anchors"** gives nothing beyond P0′ and the handshake: phase 1 of note 29
  already ranges over all source/sink choices.
- **Status.** All hand statements below are EXPLORED. The census for this note (helper T3_01)
  is EXPLORED. hZ2 stays PENDING.

## 1. Lead 1: the local structure of a mixed block (k-general)

### 1.1 The link graph

Fix an anchor e and p ∈ E_e. The other 12 points are the points of the six edges s ≠ e. The
following are k-general:
- μ_p and ν̃_p are fixed-point-free involutions of these 12 points (`mu_ex`, `mu_inj`, `nu_ex`,
  `nu_inj` in Z2Mirror, from λ = 1 and μ = 2);
- μ_{p'} = t μ_p t and ν̃_{p'} = t ν̃_p t.

Take the graph Γ_e on the 12 points whose edges are the **non-twin** links x — μ_p(x) and
x — ν̃_p(x). By the definition of the labels:

| label of s | external links of each point of E_s | degree in Γ_e |
|---|---|---|
| K | none (μ_p and ν̃_p both twin) | 0 |
| A (tA(e,s) only) | one ν̃-link | 1 |
| B (tA(s,e) only) | one μ-link | 1 |
| Z | one μ-link and one ν̃-link | 2 |

The blocks at e are the connected components of Γ_e with the two points of each edge identified.
So every component of Γ_e is one of:
- a **path** whose ends are A- or B-points and whose interior points are Z-points, with links
  alternating μ, ν̃;
- a **cycle** of Z-points, alternating, hence of even length.

An A-end is attached by a ν̃-link and a B-end by a μ-link. Alternation gives:
- an AA path has an odd number of links and an even number of interior Z-points;
- a BB path has the same;
- an AB path has an even number of links and an odd number of interior Z-points.

### 1.2 Counting in a block β

Let P_AA, P_BB, P_AB be the numbers of paths of each type in β, and z_β = |β ∩ Z|. Counting
ends gives

  2|β ∩ A| = 2 P_AA + P_AB,   2|β ∩ B| = 2 P_BB + P_AB,

and the 2 z_β Z-points are split into odd numbers on the AB paths and even numbers elsewhere.
So P_AB is even and

  **|β ∩ A| = P_AA + P_AB / 2.**

The parity question for a mixed block is the parity of P_AA + P_AB/2. Nothing below
constrains it. The formula is a restatement, not a law.

### 1.3 z_β = 1

Let E_z = {z, z'}. μ_p(z) ≠ z' and ν̃_p(z) ≠ z' because z is a Z-edge. So z and z' are not
adjacent in Γ_e, and neither lies on a cycle (a cycle would need at least four Z-points).
- A path containing both z and z' would have them adjacent. That is excluded.
- So z and z' lie on two different paths. Each has exactly one interior Z-point, so both are AB
  paths of length 2: (A-point) —ν̃— z —μ— (B-point), and the same for z'.

Hence P_AB = 2 and |β ∩ A| = P_AA + 1. The remaining A-points are paired by direct ν̃-links,
and the remaining B-points by direct μ-links. This is G3 (`g3_out`, `g3_in`) in path form:
a_β ≥ 1 and b_β ≥ 1.

Both parities of a_β occur in single-anchor models. Note 29 §2.8 gives explicit 4-block examples
for a_β = 1 and a_β = 2 at pattern (4,2). I did not check every value 1 ≤ a_β ≤ n_β − 1 for
the 5- and 6-blocks.
`lemma2B` and `lemma2B'` are vacuous there, because they need μ_p and ν̃_p to map one edge onto
one edge, and at z_β = 1 no edge is mapped onto a single edge by both maps.

### 1.4 z_β = 2

Let the Z-edges be E_1 = {z, z'} and E_2 = {w, w'}.
- **A 4-cycle on the four Z-points is exactly a `lemma2B`/`lemma2B'` configuration.** For example,
  z —μ— w —ν̃— z' —μ— w' —ν̃— z gives μ_p z = w, μ_p z' = w', ν̃_p z = w', ν̃_p z' = w, which is
  `lemma2B` with x = z, y = w. The other orientation of the cycle is `lemma2B'`. So both are
  excluded (k-general, PROVED in Lean as `lemma2B`, `lemma2B'`).
- **Two 2-cycles** (μ_p = ν̃_p on E_1 → E_2, straight or crossed) make {E_1, E_2} a closed pair.
  Then β = {E_1, E_2} is not mixed.
- **A single 2-cycle**, say z ↔ w, puts z' and w' on paths. Then β has |β ∩ A| = P_AA + P_AB/2
  with P_AB ∈ {0, 2}.
- **No cycle.** Then the four Z-points lie on paths, and P_AB ∈ {0, 2, 4}.

Both parities of a_β occur at z_β = 2 in the closed-star census (§6.1). That is a model
observation; I did not build the examples by hand.

So at z_β = 2 the local lemmas remove the 4-cycle, and only it. In a mixed block the 4-cycle
cannot occur anyway, because it would make {E_1, E_2} closed. In particular `lemma2B` and
`lemma2B'` remove no configuration of a mixed block at z_β = 2.

### 1.5 Inventory of the other inputs at a mixed block

| input | k | what it sees | effect in a mixed block |
|---|---|---|---|
| `noBlockUnion3`, `blockLaw`, BU1/BU2, R1 (note 25, note 29 §2.4) | 14 | which unions of edges are closed (P_T preserved by μ_p, ν̃_p) | fixes the pattern; at (6) the block law is vacuous, at (5,1) and (4,1,1) it equals S1 (note 25 R1); A/B-blind |
| G1 `no_cross'` | general | no A–B link | in path form: A-points never link to B-points directly (AB paths have length ≥ 2) |
| G2 `orient_closed_on` | general | U ∩ O_e closed for U without Z | needs U ∌ Z-edges, so it says nothing inside β |
| G3 `g3_out`, `g3_in` | general | no lonely non-out or non-in edge | a_β ≥ 1, b_β ≥ 1 at z_β = 1 (§1.3) |
| `lemma2B`, `lemma2B'` | general | μ_p straight and ν̃_p crossed on one pair of edges (or the reverse) | only the Z 4-cycle (§1.4) |
| `cp_agree`, `excl`, `bp`, `bp_star`, `no_mirror` | general / 14 | closed pairs | no mixed block is a closed pair (G3) |
| own bits c_x, BPin, BPout (`bp_close.py`); deficit identities D1–D3 (note 22 §2.3) | 14 | block partition; Q of a base | right sides depend on Q only (A/B-blind, §3.2) |

Step A (Φ is a bijection from W onto the non-μ_p pairs, note 23) and Step B (R4:
#{v : z ∈ v, x ∈ Φ(v)} = 2 − [μ(x) = z] − [ν(x) = z']) are stated pointwise in μ_p and ν̃_p.
They do treat a μ-link and a ν̃-link differently, but only through the two brackets. I did not
find a sum of R4 over the points of a mixed block that keeps the difference: summed over z in
a block, each point x contributes one μ-bracket and one ν̃-bracket at most, and the total is
the number of links of Γ_e inside the block, which is the degree count of §1.1 (A/B-blind).
This is an observation, not a proof that no weighted sum works.

**Conclusion of lead 1.** No input of the present toolbox depends on |β ∩ A| mod 2 in a mixed
block. This is EXPLORED: it is a statement about these tools, not a non-existence proof.

## 2. Where the k = 14 content would have to enter

At a mixed anchor, k = 14 enters only through the pattern ((6), (4,2), (5,1), (4,1,1)) and the
block law. Both are statements about closed sets. A law fixing |O_e| mod 2 in a mixed block
would have to come from one of the following:
- **(a)** a count over far vertices at e that weights the two kinds of degree-1 point (A: a
  ν̃-link, B: a μ-link) differently, for example a triangle count through p (μ-edges lie on the
  triangle with the point p; ν̃-edges do not);
- **(b)** a coupling with another anchor that sees the direction of a Q = 1 base (§3);
- **(c)** a global count, as in the handshake.

(c) is exhausted by note 29 §3: phase 1 already runs over all orientations at vertices with
z_e ≥ 1. (a) and (b) are open (§5).

## 3. Lead 2: two anchors joined by a Z-edge

### 3.1 The shared far vertices

Let {e, s} ∈ Z, with p ∈ E_e and x ∈ E_s. The four far vertices {p, x}, {p, x'}, {p', x},
{p', x'} lie in both stars. Z(e, s) means:
- {p, x} ≁ {p, x'} (¬tA(e, s));
- {p, x} ≁ {p', x} (¬tA(s, e)).

The links of E_s in Γ_e are μ_p(x), μ_p(x'), ν̃_p(x), ν̃_p(x'). The links of E_e in Γ_s are
μ_x(p), μ_x(p'), ν̃_x(p), ν̃_x(p'). These are eight adjacencies of the four shared vertices to
far vertices over other bases. They are related as follows:

- by definition, ν̃_p(x) = y ⟺ {p, x} ~ {p', y'}, and ν̃_x(p) = q ⟺ {x, p} ~ {x', q'};
- CROSS (note 22 §2.2): ν̃_p(u) = u' iff μ_u(p) = p'. This is the only identity that links the
  stars at different points directly;
- the partner orbit of v = {p, x} (the common neighbours of v and tv = {p', x'}) is one t-orbit
  (`partner`, Z2Partner). By `partner_kind` (Z2QuotientMate) it is of type 1 (it shares one edge
  with the base, `type1_mate_zero`), of type 0 (disjoint, `type0_mate`), or the mate.

The partner of v ties Γ_e and Γ_s at the shared vertices. I did not find a way to read the
direction of a Q = 1 base off the partner equations: they are stated in terms of Q and sB, and Q
does not see the direction.

### 3.2 Own bits along a Z-base

For an anchor e and points x, y off E_e (on different edges),
c_x(y) = [μ_x(p) = y] + [μ_x(p') = y] + [ν̃_x(y) ∈ E_e] (`bp_close.py` `own_bits`).
- BPin bounds c_x(y) + c_y(x) by |B| − 2 when x and y are in the same block B.
- BPout bounds c_x(y) by |B_x| − 1 otherwise (`bp_excess`).

These bounds depend on the block partition only, which is reversal-invariant (§4.2).

The k = 14 counts that sum such bits over a base c are the deficit identities of note 22 §2.3:
- (D1) Σ_{c disjoint from base(o)} (1 − sB(o, c)) = 2 − Q(o, mate o);
- (D2) Σ_{o disjoint from c} (1 − sB(o, c)) = 4 − 2Q_c;
- (D3) Σ_{o meets c at s} sB(o, c) = 4 − 2Q_c.

Their right sides depend on Q only:
- a K-base gives 0 in (D2) and (D3);
- a Q = 1 base gives 2, whichever its direction;
- a Z-base gives 4.

So none of these constraints changes when every Q = 1 base at e and at s is reversed. In
particular they treat (|O_e|, |O_s|) mod 2 = (0, 0), (0, 1), (1, 0) and (1, 1) alike as far as
their right sides go.

### 3.3 Handshake summed over Z-edges

Σ_e a_e = |L| (handshake, note 29 §3.1). Summing P1 or Law O over the ends of the Z-bases adds
nothing: the vertices with z_e ≥ 1 have no parity constraint in the predicate (note 29 §3.2).
A "Z-edge handshake" would need a per-Z-base relation between O_e and O_s, which §3.1–3.2
do not give.

**Conclusion of lead 2.** No joint law on |O_e| + |O_s| mod 2 from present tools. The
helper census (§6) gives the observed distribution of (|O_e| mod 2, |O_s| mod 2) on Z-bases
in the closed-star model (EXPLORED).

## 4. Lead 3: κ_e = 1, z_e = 0 (|O_e| ∈ {1, 6})

### 4.1 What source and sink mean

Let K_e = {k}. By P0 (`p0_k1`) and P0′ (`p0_src_sink`), e is either a source (O_e = all six:
tA(e, s) for every s) or a sink (O_e = {k}: tA(s, e) for every s).
- **Source** ⟺ μ_p is twin on every E_s ⟺ **μ_p = t** on the 12 points. In the λ = 1 matching of
  N(p), the 12 far neighbours of p are paired as {p, x} — {p, x'}.
- **Sink** ⟺ tA(s, e) for all s ⟺ ν̃_p is twin on every E_s ⟺ **ν̃_p = t**, i.e.
  {p, x} ~ {p', x} for all x. Equivalently, by CROSS (note 22 §2.2), μ_x(p) = p' for all
  twelve x off E_e.

A source is a statement about the star of p. A sink is a statement about the twelve stars of the
points x.

### 4.2 Symmetry of the present laws

Reversing every orientation (tA(e, s) ↔ tA(s, e) for all bases) swaps A and B and fixes K and Z.
- G1, G2, G3, P0, P0′, Law O, the patterns, the block law and BP are all invariant under this
  reversal, and so is the predicate `VtxLaw`. Note 29 states each law in a symmetric form, or
  as an out/in pair (`g3_out`/`g3_in`, `p1_out`/`p1_in`).
- So no consequence of these laws distinguishes a source from a sink at a κ_e = 1, z_e = 0
  anchor.
- The equations are not reversal-invariant. A μ-adjacency {p, x} ~ {p, y} has the common
  neighbour p ∈ N(a), which is its unique λ-witness. A ν̃-adjacency {p, x} ~ {p', y'} has its
  λ-witness among the far vertices. So a law that excludes sources, or sinks, at κ_e = 1 is
  possible in principle. It must use the λ-witness of an adjacency.

The first input of this kind I could find is the triangle {p, {p, x}, {p, x'}} at a source. It
gives the λ-witness p for the 12 μ-edges at p. That is the definition of μ_p, so it is
tautological. I found no count over these triangles that yields a contradiction or a parity.

### 4.3 "6 at too many anchors"

- Sources are pairwise non-adjacent in L (two L-adjacent sources would make the base K), and so
  are sinks. That is `p0_bip`.
- A source contributes a_e = 5 and a sink 0. The handshake Σ a_e = |L| is the parity n₅ of
  note 29 §3.1.
- The phase-1 DFS of note 29 §3.4 tries every source/sink assignment. So "too many sources"
  excludes nothing beyond the 930 classes: the 6 handshake classes and the P0′ classes.

### 4.4 Follow-up pass: the vertex equations that see the direction, and why they cancel

The coordinator asked for one more pass on the asymmetry of §4.2. The question was which vertex
equations (λ = 1, μ = 2) distinguish a source from a sink, and whether counting them fixes
|O_e| ∈ {1, 6}.

**Setting.** n = m − 1 = 6 is the number of edges off e, and W = D_e is the set of the 60 far
vertices disjoint from E_e. For v ∈ W:
- Φ(v) = {z : {p, z} ~ v} and Ψ(v) = {z : {p', z} ~ v}. Both are 2-sets, because v ≁ p and μ = 2
  (note 23 Step A).
- m_s(v) = |v ∩ E_s| + |Φ(v) ∩ E_s| + |Ψ(v) ∩ E_s| for s ≠ e. Then Σ_s m_s(v) = 6 and
  Σ_v m_s(v) = 20 + 20 + 20 = 60 for every s.

**The direction-sensitive equations.** There are exactly two kinds, one per side of a base
{e, s}, x ∈ E_s.

- (O) The pair {p, x}, {p, x'}, which shares the point p.
  - If s ∈ O_e, it is an edge, and its λ-witness is p.
  - Otherwise it is a non-edge with two common neighbours. One is p. The other is a vertex of W:
    I checked that every other candidate is excluded by injectivity of μ_p or ν̃_p.
  - Consequences:
    - PHI_TWIN: #{v : Φ(v) is a twin pair E_s} = n − |O_e|. This is Step A.
    - PSI_TWIN: the same count for Ψ, by flip.
    - VPHI_TWIN: #{(v, x) : x ∈ v, x' ∈ Φ(v)} = 2(n − |O_e|). Here v = {x, ν̃_x(p')}, which lies in
      W iff ν̃_x is not twin on E_e, i.e. iff s ∉ O_e.
- (I) The pair {p, x}, {p', x}, which shares the point x.
  - If s ∈ I_e, it is an edge, and its λ-witness is x.
  - Otherwise its common neighbours are x and one more vertex c. c ∉ W exactly when
    ν̃_p μ_p x = x' (c = {p, μ_p x}) or μ_p ν̃_p x = x' (c = {p', ·}). Both need s ∈ Z_e.
  - Consequences:
    - PP_SAME: #{(v, x) : x ∈ Φ(v) ∩ Ψ(v)} = 2(n − |I_e|) − ζ_e, where
      ζ_e = #{x on Z-edges : ν̃_p μ_p x = x'} + #{x on Z-edges : μ_p ν̃_p x = x'}.
    - VPHI_SAME: #{(v, x) : x ∈ v ∩ Φ(v)} = 2(n − |I_e|). Here v = {x, μ_x(p)}, which lies in W
      iff μ_x(p) ≠ p', i.e. iff s ∉ I_e.

The remaining coincidence is x ∈ Φ(v), x' ∈ Ψ(v). It says that v is a common neighbour of
u = {p, x} and tu, so it is the partner orbit of u. That orbit lies outside W exactly when it
shares the edge e:
- the mate at a K-base;
- type 1 sharing e at a Z-base, which happens iff ν̃_p μ_p x = x.

It lies in W otherwise, by `partner_kind`; for an L-base it is type 0. So
PP_TWIN = 4(n − κ_e) − 2τ_e, with τ_e = #{x on Z-edges : ν̃_p μ_p x = x}. This term is
A/B-blind.

**The collision identity (k-general).** The coincidences of the multiset v ⊎ Φ(v) ⊎ Ψ(v) inside
an edge are exactly the six kinds above, with v–Ψ counted like v–Φ by flip. Summing them gives

  C(e) := Σ_{v ∈ W} Σ_{s ≠ e} C(m_s(v), 2)
        = 4(n − |I_e|) + 4(n − |O_e|) + 2(n − |O_e|) + 2(n − |I_e|) − ζ_e + 4(n − κ_e) − 2τ_e
        = 6(2n − |O_e| − |I_e|) + 4(n − κ_e) − 2τ_e − ζ_e
        = 10(n − κ_e) + 6 z_e − 2τ_e − ζ_e,

using |O_e| + |I_e| = n + κ_e − z_e. **The O-side and the I-side enter with the same weight 6.**
So C(e) depends on the Q = 1 bases only through their number, not their direction. At z_e = 0
it equals 10(6 − κ_e), whatever the orientation.

**Source and sink at κ_e = 1, z_e = 0.**

| count | source (O_e = all, I_e = K_e) | sink (O_e = K_e, I_e = all) |
|---|---|---|
| PHI_TWIN + PSI_TWIN | 0 | 10 |
| VPHI_TWIN + VPSI_TWIN | 0 | 20 |
| PP_SAME | 10 | 0 |
| VPHI_SAME + VPSI_SAME | 20 | 0 |
| PP_TWIN | 20 | 20 |
| C(e) | 50 | 50 |

Every row except PP_TWIN and C(e) takes different values at a source and at a sink. None of
these counts has a value known independently, so none of them excludes either case. Two
observations follow:
- At a source, μ_p = t, so the non-μ_p pairs are exactly the pairs of points from different
  edges off e. Step A then makes Φ a **permutation of W**, and Ψ = tΦt.
- At a sink, Φ hits the five twin pairs E_s, s ∈ F, once each.

**Why it cancels.** To fix |O_e| one needs an independent value of one of these counts. The only
k = 14 input that acts on the multiset m(v) is the block law:
- m_B(v) = |B| for every block B;
- at (5,1), this is m_k(v) = 1 and m_F(v) = 5 (S1, note 25 R1).

This constrains the sums of m_s over blocks, and the K-edge only. A twin image Φ(v) = E_s or a
coincidence x ∈ Φ(v) ∩ Ψ(v) adds 2 to m_s for one s inside the 5-block F, and both are
compatible with m_F(v) = 5. The second moment C(e) is the first quantity that sees the
coincidences, and it does not see the direction. So within the present inputs, the source/sink
choice remains free. The counts are identities in |O_e| and |I_e|, not constraints on them.

**(b) At a Z-base {e, s}.** The Z-edges enter C(e) only through τ_e and ζ_e. τ_e counts the
type-1 partner orbits over Z-bases at e that share e. A type-1 orbit over {e, s} shares exactly
one of e and s. So τ_e + τ_s, restricted to the base {e, s}, is the number of type-1 orbits
over it: 0, 1 or 2 of its two orbits. (`type1_mate_zero` forces Q = 0, i.e. Z, for type 1.)
- This is a coupling between e and s.
- It involves the partner types, not the directions of the Q = 1 bases.
- Without an independent value of C(e) it fixes nothing.

I found no relation between (source/sink at e, at s) and these terms. In the κ_e = 1, z_e = 0
sense, an end of a Z-base is never a source or a sink, since z ≥ 1 there.

**(c) Screen.** `scripts/z2_mixed_blocks/screen_collision.py` checks the nine counts on the 363
controls (`q0_ctl.pkl`), at every anchor e and both points p ∈ E_e:
- run through `run_child.py 280`, rc 0, 12.0 s;
- log `scripts/z2_mixed_blocks/logs/screen_collision.log`;
- result: 7,824 checks per identity, 0 failures.

**The controls have no Q = 1 base.** Every stratum (m, κ, z, a, b) in the log has
a = b = 0:
- m = 11: κ ∈ {2, 4, 6, 10};
- m = 2: κ = 1.

So the screen tests the identities only where O_e = I_e = K_e. It does not test the
direction-sensitive terms, as the brief anticipates for laws about Q = 1 bases. No candidate law
came out, so nothing was sent to a helper and there is no HANDOFF.

**Conclusion of lead 3.** The uniform orientation is decided neither by the present local laws
nor by the handshake. A law would need an input that sees the asymmetry of §4.2. The helper
census forces sources and sinks at κ ∈ {0, 1, 2} and records whether the GF(2) and LP systems
of the closed-star model distinguish them (§6).

## 5. Exact configurations still free

These are unchanged from note 29 §2.8. With the notation of §1:

| configuration | free quantity | constraint known | status |
|---|---|---|---|
| z_e = 1, κ_e = 0, z in a 4-block of (4,2) or in (6) | a_β = P_AA + 1 ∈ [1, n_β − 1] | G3 (P1) | PENDING |
| z_e = 1, κ_e = 1, z in the 5-block | a_e ∈ [1, 3] | G3 | PENDING |
| z_e = 1, κ_e = 2, z in the 4-block | a_e ∈ {1, 2} | G3 | PENDING |
| z_e = 2, both Z-edges in one 4-, 5- or 6-block | a_β = P_AA + P_AB/2, with P_AB ∈ {0, 2, 4} | no Z 4-cycle (`lemma2B`, `lemma2B'`) | PENDING |
| κ_e = 1, z_e = 0 | source (μ_p = t) or sink (ν̃_p = t) | P0′ bipartiteness, handshake | PENDING |

Possible inputs that are not yet used:
- (a) a λ-witness count that separates μ-edges from ν̃-edges (§2, §4.2);
- (b) a partner-orbit computation over a Z-base that keeps the directions of the four adjacent
  bases (§3.1).

Neither is worked out here.

## 6. Census

**Before.** Note 29 §3.4: 930 of 332,682 (K, L) classes excluded by the per-vertex predicate
(EXPLORED, Python, conditional on the laws of note 29, which are PROVED in Lean as `vtx_law`).

**After.** Unchanged: 930 of 332,682. No new law reached Lean, so no census rerun was requested
(brief: reruns follow each Lean law).

**Closed-star census (helper T3_01).** Spec `scratch/hz2_p26/helper_specs/T3_01_strat_orient.md`,
script `scripts/z2_mixed_blocks/strat_orient.py`, report
`scratch/hz2_p26/helper_out/T3_01_strat_orient.out.md`. Results: §6.1.

### 6.1 Helper results

I reviewed `strat_orient.py` against the spec before using its output.
- The force skeleton is as specified. `draw_stars_from_skeleton` asserts CROSS.
- After `sc.close` it asserts label preservation and `bp_score_of == 0`.
- `is_allowed` tests every sub-multiset for sum 3.

The report states no deviation. The helper reports 0 assertion failures, and the logs are
`scripts/z2_mixed_blocks/logs/run{1..5}_*.log`. All of this is EXPLORED: the closed-star model
imposes the star-level equations and BP, not the full graph.

| item | runs | draws / closed / admissible |
|---|---|---|
| 1. census K = ∅, gf2 all (ALL7 on chunk 1, ≈ 2.5 s each) | seeds 101–103 | 65 / 65 / 64 |
| 2. census K = {01}, gf2 all | seeds 201–202 | 45 / 45 / 44 |
| 3. force source/sink, κ = 1 (gf2 and lp at anchor 0) | seeds 301, 302, 311 | 95 / 95 / 73 |
| 4. force source/sink, κ = 2 (gf2 at anchor 0) | seed 401 | 40 / 40 / 37 |
| 5. force source/sink, κ = 0 (gf2 at anchor 0) | seed 501 | 40 / 40 / 38 |

Rejections (not allowed) were all patterns with a 3-subset: (3,3) ×5 and (3,2,1) ×21 in item 3,
(2,2,1,1) ×3 in item 4.

**Lead 1 (mixed blocks).** Both parities of a_β occur in every populated stratum
(size, z_β):
- for the 6-block at z_β = 1, …, 5;
- for the 5-block at z_β = 1, …, 4.

Examples:
- item 1, 6-blocks: z_β = 1 → 3 even / 5 odd; z_β = 2 → 12 / 9; z_β = 3 → 25 / 35;
- item 2, 5-blocks: z_β = 2 → 4 / 3; z_β = 3 → 15 / 10; z_β = 4 → 20 / 15.

4-blocks are rare: 5 mixed 4-blocks in all items together.
- (4, z_β = 2) occurs with a_β even (items 1, 3) and odd (item 5).
- (4, 1) and (4, 3) occur once each. Every single-anchor GF(2) system solved in items 1 and 2 is `consistent`
(448 + 308 anchor systems), and so are the 19 ALL7 systems of chunk 1 (log
`run1_census_empty_s101.log`).

**Lead 2 (Z-bases).** All four classes (|O_e| mod 2, |O_s| mod 2) occur on Z-bases with both
ends mixed:
- item 1: (0,0) 143, (0,1) 160, (1,0) 124, (1,1) 161;
- item 2: 79, 92, 108, 100;
- items 3–5 are similar.

**Lead 3 (source/sink, anchor 0).**
- κ = 1 (item 3), GF(2): source 30 `consistent`, sink 20 `consistent`.
- κ = 1, LP: source 10 feasible (status 0), sink 12 feasible and 1 infeasible (status 2, log
  `run3_force_sink_1_lp_s311.log` line 65). One infeasible LP out of 13 is in line with the
  ≈ 25 % LP infeasibility that note 29 and earlier notes attribute to the star draws. It is not
  evidence against sinks.
- κ = 2 (item 4): 37 `consistent`, with source and sink not separated in the key, since
  |O_e| ∈ {2, 6} is even for both.
- κ = 0 (item 5): 38 `consistent`.

**Sanity checks visible in the tables.**
- (5,1) with z_e = 5 always has |O_e| odd (Law O: O_e = K_e).
- (6) with z_e = 6 always has |O_e| = 0.
- No anchor has κ_e ≥ 3.

**Coverage gaps.** The draws contain:
- no (4,1,1) anchor with z_e ≥ 1, so the case z_e = 1, κ_e = 2 is not sampled;
- only 5 anchors with a mixed 4-block;
- no (2,2,2) anchor.

**Reading.** The closed-star model separates neither parity in mixed blocks, nor the parity
pairs on Z-bases, nor source from sink. This agrees with §1–§4, and it is evidence about the
model, not about the graph.

## 7. Status

| item | content | status |
|---|---|---|
| §1.1–1.2 path decomposition | \|β ∩ A\| = P_AA + P_AB/2 | EXPLORED (hand derivation, k-general; not in Lean) |
| §1.3 z_β = 1 | two AB paths of length 2; equals G3 | EXPLORED (hand); G3 itself PROVED (choice-free), [propext, Quot.sound]: `g3_out`, `g3_in` |
| §1.4 z_β = 2 | the Z 4-cycle is a `lemma2B`/`lemma2B'` configuration | EXPLORED (hand); the lemmas PROVED (choice-free), [propext, Quot.sound] |
| §1.5, §3.2 A/B-blindness of the toolbox | own bits, block law, BP, R4 | EXPLORED (hand inspection of statements) |
| §4.1 source ⟺ μ_p = t, sink ⟺ ν̃_p = t | definitions unwound | EXPLORED (hand); P0′ PROVED (choice-free), [propext, Quot.sound]: `p0_src_sink`, `p0_bip` |
| §4.2 reversal invariance of present laws | | EXPLORED (hand inspection) |
| §4.4 collision identity C(e) and its nine component counts | k-general; blind to the direction of Q = 1 bases | EXPLORED (hand derivation; screen 7,824 × 9 checks, 0 failures, but no Q = 1 base in the controls) |
| mixed-block parity law | | PENDING (none found) |
| source/sink law at κ_e = 1, z_e = 0 | | PENDING (none found) |
| census | 930 / 332,682, unchanged | EXPLORED (Python, note 29) |
| hZ2 | | PENDING |

## Lean

No law was handed off to T3L, so this section is empty. No Lean module was written for this
note.
