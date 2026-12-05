# An involution of a putative srg(99,14,1,2) whose fixed vertex lies in no 3×3 grid

Problem statement, updated 2026-12-03 (originally 2026-11-24). It is self-contained: every definition and every fact used is stated and proved here, or comes with a published reference. Status: **open**.

We are looking for a pen-and-paper argument, preferably a finite counting, parity or algebraic one, that can later be formalized in a proof assistant. An argument stated in terms of the finite equation system of §3 is the easiest to formalize, but any rigorous argument is welcome.

## 0. Context

A strongly regular graph with parameters $(99,14,1,2)$ is called **Conway's 99-graph**. Whether one exists is a well-known open problem. If one exists, we want to show that its automorphism group is trivial. Every case of that statement has been settled except the following one:

> **(H)** No automorphism $t$ of order 2 has exactly one fixed vertex.

Every involution of an $\operatorname{srg}(99,14,1,2)$ has exactly one fixed vertex (A. A. Makhnev, I. M. Minakova, on automorphisms of strongly regular graphs with $\lambda = 1$, $\mu = 2$, 2004), so (H) is the whole order-2 case.

Hypothesis (H) splits by a set $K$, defined in §1. Every case with $K \ne \emptyset$ has been excluded by an exhaustive computer search, run by two independent programs. That is a computational result, not a formal proof. **The case** $K = \emptyset$ **is the only one left.**

On the computational side, a 7-adic rank/Schur-complement reduction on the rank-22 odd eigenlattice (without Borcherds' lattice classification; see §7) has reduced the search tree for $K = \emptyset$ from $\sim 3 \cdot 10^{13}$ nodes to $\sim 2 \cdot 10^{10}$ nodes, making a dual-engine computational refutation feasible on commodity hardware in weeks. Every mathematical pruning rule used in that search—both the combinatorial cuts and the complete 7-adic chain (Milgram's formula, van der Blij's theorem, `R13`, `R13+Leg`, `Leg49`, `Rank2_49`, unconditional `Val7_Odd` at rank 13, and $O(49)$ invariance at rank 12)—is now formally proved in Lean 4 directly from the quotient system (zero external lattice-theory citations). However, $K = \emptyset$ remains open, and even a completed dual-engine exhaustion would remain a computer-assisted result (the exhaustive search loop stays outside the Lean kernel). We therefore still seek a short, conceptual mathematical argument — or a sharp structural cut inside the remaining core described in §7 — that can be formalized cleanly.

## 1. The question

Let $G$ be an $\operatorname{srg}(99,14,1,2)$. So $G$ is 14-regular on 99 vertices, adjacent vertices have exactly $\lambda = 1$ common neighbour, and non-adjacent vertices have exactly $\mu = 2$. Let $t \in \operatorname{Aut}(G)$ be an involution with exactly one fixed vertex $a$.

**Lines.** Since $\lambda = 1$, every edge lies in exactly one triangle. In particular $N(a)$ induces a perfect matching with 7 edges $E_i = \{i^0, i^1\}$, $i = 1,\dots,7$. For a point $p = i^\alpha$, write $p' = i^{1-\alpha}$ for its twin. The triangles through $a$ are exactly the 7 **lines** $L_i = \{a, i^0, i^1\}$.

**Grids.** A 3×3 grid is a set of 9 vertices whose induced subgraph is $K_3 \square K_3$, the rook's graph. When $\lambda = 1$, a 9-set carrying the 18 edges of $K_3 \square K_3$ is automatically induced: an extra edge between two vertices in different rows and columns would give that edge two common neighbours.

**Question.** Prove that the fixed vertex $a$ lies in some 3×3 grid.

**Definition of** $K$**.** A grid through $a$ contains exactly two lines through $a$, say $L_i$ and $L_j$. Call $\{i,j\}$ a **K-pair** and let $K$ be the set of K-pairs. The question asks to prove $K \ne \emptyset$.

**A sufficient statement that does not mention** $t$**.** Every grid through $a$ is $t$-invariant: it is determined by $L_i, L_j$, both $t$-invariant by Fact 2.1 below. Conversely, an involution acting on a 9-set has a fixed point, so a $t$-invariant grid contains $a$. The grids missing $a$ therefore come in pairs $\{\Gamma, t\Gamma\}$, and

$$
\#\{\text{3×3 grids of } G\} \equiv |K| \pmod 2.
$$

**So it suffices to prove that every** $\operatorname{srg}(99,14,1,2)$ **has an odd number of 3×3 grids.**

## 2. Basic facts about $t$, with proofs

Let $\Delta$ be the set of vertices at distance 2 from $a$. Then $|\Delta| = 99 - 1 - 14 = 84$.

**Fact 2.0.** If $x \sim t(x)$, then $x \in N(a)$.

*Proof.* The edge $\{x, tx\}$ lies in a unique triangle $\{x, tx, z\}$. $t$ maps this triangle to itself and swaps $x$ and $tx$, so it fixes $z$. Hence $z = a$, and $x \sim a$. ∎

**Fact 2.1.** $t(i^\alpha) = i^{1-\alpha}$ for every $i$ and $\alpha$. In particular $t$ fixes every line $L_i$.

*Proof.* Let $P$ be the permutation matrix of $t$ and $A$ the adjacency matrix of $G$. Set $\alpha_0 = \operatorname{tr} P = 1$ and $\alpha_1 = \operatorname{tr}(PA) = \#\{x : x \sim tx\}$.

Since $A^2 = 12I + 2J - A$, the eigenvalues of $A$ are $14$, $3$ (multiplicity 54) and $-4$ (multiplicity 44). The projection onto the 3-eigenspace is $E_3 = (A + 4I)/7 - 2J/77$. $P$ commutes with $E_3$ and acts on that rational eigenspace as an involution, so $\operatorname{tr}(PE_3)$ is an integer. Now

$$
\operatorname{tr}(PE_3) = \frac{\alpha_1 + 4\alpha_0}{7} - \frac{2 \cdot 99}{77} = \frac{\alpha_1 - 14}{7},
$$

so $\alpha_1 \equiv 0 \pmod 7$.

By Fact 2.0, $\alpha_1 \le 14$. Also $\alpha_1$ is even, because $t$ acts without fixed points on the set $\{x : x \sim tx\}$. Hence $\alpha_1 \in \{0, 14\}$.

Now $t$ permutes the 7 lines through $a$. Since 7 is odd, it fixes one of them, and it swaps the two adjacent points of that line other than $a$. So $\alpha_1 \ge 2$, and therefore $\alpha_1 = 14$. Then every $x \in N(a)$ satisfies $tx \sim x$ with $tx \in N(a)$. The only neighbour of $x$ in $N(a)$ is $x'$, so $tx = x'$. ∎

**Fact 2.2 (labels).** Each $y \in \Delta$ has exactly two neighbours in $N(a)$, by $\mu = 2$ for $(a, y)$, and they lie in different edges $E_i \ne E_j$. Conversely, for points $p = i^\alpha$, $q = j^\beta$ with $i \ne j$, there is exactly one $y \in \Delta$ adjacent to both. So $\Delta$ is in bijection with the 84 pairs $\{i^\alpha, j^\beta\}$ with $i \ne j$, and we write $y = \{i^\alpha, j^\beta\}$. By Fact 2.1, $t\{i^\alpha, j^\beta\} = \{i^{1-\alpha}, j^{1-\beta}\}$, and $t$ has no fixed point on $\Delta$.

*Proof.* If $y$ were adjacent to $i^0$ and $i^1$, the edge $i^0 i^1$ would lie in two triangles. For the converse: $p \not\sim q$, so $p$ and $q$ have exactly two common neighbours. One is $a$. The other is not in $N(a)$, since the only neighbour of $p$ in $N(a)$ is $p'$, and $p' \not\sim q$. ∎

**Fact 2.3.** $y \not\sim ty$ for $y \in \Delta$, by Fact 2.0. Each $y \in \Delta$ has 2 neighbours in $N(a)$ and 12 in $\Delta$.

**Orbits.** $t$ has 42 orbits on $\Delta$. For each **base** $\{i,j\}$, one of the 21 pairs of indices, there are two orbits:

- $O^+_{ij} = \{\{i^0 j^0\}, \{i^1 j^1\}\}$;
- $O^-_{ij} = \{\{i^0 j^1\}, \{i^1 j^0\}\}$.

Write $e(O)$ for the base of $O$. The other orbit on the same base is the **mate** $\bar O$.

**Fact 2.4 (grids in coordinates).** $\{i,j\} \in K$ if and only if $\{i^0j^0\} \sim \{i^0j^1\}$ and $\{i^0j^0\} \sim \{i^1j^0\}$, i.e. if and only if $y = \{i^0j^0\}$ is adjacent to both vertices of its mate orbit.

*Proof.* Label the 3×3 array by rows and columns in $\{*, 0, 1\}$: $(*,*) = a$, $(\alpha,*) = i^\alpha$, $(*,\beta) = j^\beta$, and $(\alpha,\beta) = \{i^\alpha j^\beta\}$. Rows $*$ and columns $*$ are the lines $L_j$ and $L_i$. The other rows and columns are triangles exactly under the stated adjacencies, together with their $t$-images. Conversely, a grid through $a$ containing $L_i, L_j$ must have this form, by Fact 2.2. ∎

## 3. The finite equation system

Fix a representative $y_O \in O$ for each orbit.

**Data of** $(G, t)$**.**

- $Q(O,O') \in \{0,1,2\}$ is the number of neighbours of $y_O$ in $O'$. It does not depend on the choice of $y_O$, because $t$ is an automorphism.
- $S(O,O')$ is $+1$ if $y_O \sim y_{O'}$, $-1$ if $y_O \sim t\,y_{O'}$, and $0$ otherwise (both or neither).

**Fixed geometric data.**

- $M(O,O') = |e(O) \cap e(O')| \in \{0,1,2\}$.
- $E_v(O) = [v \in e(O)]$ for $v = 1,\dots,7$.
- $g_v(O)$ is $+1$ if $v^0 \in y_O$, $-1$ if $v^1 \in y_O$, and $0$ if $v \notin e(O)$.
- $\Gamma(O,O') = \sum_{v} g_v(O) g_v(O')$.

**Theorem 3.1.** $Q$ and $S$ are symmetric with zero diagonal, and $|S(O,O')| = 1$ exactly when $Q(O,O') = 1$. For all orbits $O, O'$ and all $v$:

$$
\text{(U)}\qquad \sum_W Q(O,W)\,Q(W,O') + Q(O,O') + M(O,O') = 12\,\delta_{OO'} + 4,
$$

$$
\text{(Ue)}\qquad \sum_{W:\ v \in e(W)} Q(O,W) = 4 - 2E_v(O),
$$

$$
\text{(S)}\qquad \sum_W S(O,W)\,S(W,O') + S(O,O') = 12\,\delta_{OO'} - \Gamma(O,O'),
$$

$$
\text{(So)}\qquad \sum_W g_v(W)\,S(O,W) = 0.
$$

*Proof.*

- **Symmetry and diagonal.** Symmetry holds because $t$ is an automorphism of order 2. The diagonal is zero by Fact 2.3.
- **(U) and (S).** Let $X$ be the adjacency matrix of $G$ on $\Delta$. For $y, z \in \Delta$, count the common neighbours of $y$ and $z$: none is $a$, $|y \cap z|$ lie in $N(a)$ (common points of the labels), and the rest lie in $\Delta$. With $A^2 = 12I + 2J - A$ this gives $X^2 + X = 12I + 2J - N$, where $N(y,z) = |y \cap z|$. Evaluate at $(y_O, y_{O'})$ and at $(y_O, t y_{O'})$, then add and subtract. Grouping $z \in \Delta$ by orbits and using $X(tz, tw) = X(z,w)$ turns the left sides into $Q^2 + Q$ and $S^2 + S$. For each index $v$ common to $e(O)$ and $e(O')$, the point of $y_O$ on $E_v$ lies in exactly one of $y_{O'}$, $t y_{O'}$, and it lies in $y_{O'}$ exactly when $g_v(O) g_v(O') = 1$. So $N(y_O, y_{O'}) + N(y_O, t y_{O'}) = M(O,O')$ and $N(y_O, y_{O'}) - N(y_O, t y_{O'}) = \Gamma(O,O')$. The $\delta$ terms come from $y_O = y_{O'}$ (and $y_O \ne t y_{O'}$).
- **(Ue) and (So).** Fix $y \in \Delta$ and a point $p \in N(a)$, and let $c_y(p)$ be the number of $z \in \Delta$ with $z \sim y$ and $p \in z$, i.e. the number of common neighbours of $y$ and $p$ in $\Delta$. If $p \in y$, then $c_y(p) = 1$ by $\lambda = 1$; the common neighbour is not $a$ and not $p'$. If $p \notin y$, then $c_y(p) = 2 - [p' \in y]$ by $\mu = 2$. Hence $c_y(v^0) + c_y(v^1) = 4 - 2[v \in e(y)]$, which is (Ue), and $c_y(v^0) - c_y(v^1) = 0$ in both cases. Since $g_v(tz) = -g_v(z)$, the second identity is (So).
- $|S| = 1$ **exactly when** $Q = 1$**.** This is immediate from the definitions. ∎

A pair $(Q,S)$ with all these properties is called a **quotient system**. Here $Q(O,\bar O) = 2$ exactly when $e(O) \in K$, by Fact 2.4.

> **Target (T0).** There is no quotient system on the 42 orbits with $Q(O, \bar O) \le 1$ for every $O$.

(T0) answers the question. One could also show that every quotient system rebuilds a $t$-invariant graph, but this is not needed.

**Symmetry.** The group $W(B_7) = 2^7 \rtimes S_7$ permutes the indices and swaps $v^0 \leftrightarrow v^1$ inside an index. It acts on orbits with signs: $S(O,O') \mapsto \varepsilon_O \varepsilon_{O'} S(\pi O, \pi O')$. It preserves the system and the condition $K = \emptyset$. The central element (all swaps at once) acts trivially, so the effective group has order 322,560.

**Sign gauge.** Changing the representative of $O$ multiplies row and column $O$ of $S$, and $g_\cdot(O)$, by $-1$. The system is invariant under this. Only products of $S$-entries around closed walks are gauge invariant.

## 4. Elementary consequences, with proofs

1. **Rows.** Summing (Ue) over $v$ counts each $W$ twice, so $\sum_W Q(O,W) = 12$. Together with the diagonal of (U), $\sum_W Q(O,W)^2 = 16 - 2 = 14$. So each row of $Q$ has exactly one entry 2 and ten entries 1. The entry 2 sits at the **partner** $O^*$ of $O$.
2. **Partner pairing.** $Q$ is symmetric, so $O \mapsto O^*$ is a fixed-point-free involution: 21 partner pairs. In the graph, the two common neighbours of $y$ and $ty$ form one orbit $\{w, tw\}$ (Facts 2.2 and 2.3), which gives an induced 4-cycle $y, w, ty, tw$. $K$ is exactly the set of bases with $O^* = \bar O$, so $K = \emptyset$ means that no orbit is partnered with its mate.
3. **Line sums.** For $O$ over $\{i,j\}$, the row of $O$ sums to 2 over the orbits whose base contains $i$, to 2 over those containing $j$, and to 4 over those containing any other $v$. This is (Ue).
4. **Partner types** when $K = \emptyset$. Either $|e(O^*) \cap e(O)| = 1$ (a *star* partner), or $e(O^*) \cap e(O) = \emptyset$ (a *Kneser* partner). In the star case, say with common index $v$, the line sum of item 3 at $v$ is 2. The partner uses all of it, so every other orbit over a base through $v$ has $Q = 0$ in the row of $O$, in particular $Q(O, \bar O) = 0$ and $Q(O^*, \bar O) = 0$.
5. **Single-arc mates ($Q(O, \bar O) = 1$).** If $Q(O, \bar O) = 1$, then (U) and (S) at $(O, \bar O)$ force a unique common quotient neighbour $W_0$ with $Q(O, W_0) = Q(\bar O, W_0) = 1$ and $S(O, W_0) S(W_0, \bar O) = -S(O, \bar O)$. Moreover $e(W_0) \cap e(O) = \emptyset$ (by (So) on the shared indices), and both $O^*$ and $(\bar O)^*$ must be Kneser partners ($e(O^*) \cap e(O) = \emptyset$).
6. **Partner cycles and excluded $K_{1,3}$ blocks.** For each of the 21 partner pairs, join the base of $O$ to the base of $O^*$. This gives a 2-regular multigraph on the 21 bases whose loops are exactly the K-pairs. When $K = \emptyset$ it is a disjoint union of cycles of total length 21. **So when $K = \emptyset$ there is a partner cycle of odd length.** Moreover, no $K_{1,3}$ partner cycle can occur (using the even rank-15 projector $M_{sQ} = 6I + J - M - 2Q \succeq 0$, a closed 3-point block on one line forces a contradiction; $K_3$ partner cycles are also excluded by a single-engine search, not yet proved on paper).
7. **Grids outside $a$ and triangle neighbourhoods.** At $k = 14$, every vertex outside any $3 \times 3$ grid has *exactly* $1$ neighbour in that grid (the variance of external degrees into a 9-grid vanishes only at $m = 7$). Also, for any $t$-invariant 4-cycle $\{y, w, ty, tw\}$ forming a partner pair, the apex of any triangle using an edge of the cycle avoids the partner orbit.
8. **Consistency facts.** These are stated without proof and are not needed. $Q$ has spectrum $12^1, (-2)^6, 3^{20}, (-4)^{15}$. $S$ has spectrum $0^7, 3^{20}, (-4)^{15}$ with $\ker S = \operatorname{span}\{g_v\}$. $(S - 3I)(S + 4I) = -\Gamma$ and $\operatorname{tr} S^2 = 420$. The matrices $M_{sQ} = 6I + J - M - 2Q$ (rank 15), $M_{sS} = 12I - \Gamma - 4S = S(S - 3I)$ (rank 15), $M_{rS} = 12I - \Gamma + 3S$ (rank 20), and $M_{rQ} = 60I - 4J - 3M + 15Q$ (rank 20) are all positive semidefinite. All of this is consistent and gives no contradiction by itself.

## 5. Sufficient targets

Each of the following implies (T0).

- **(T1) Even partner cycles.** Every non-loop cycle of the partner multigraph (§4.6) has even length.
- **(T2) Odd number of grids.** An $\operatorname{srg}(99,14,1,2)$ has an odd number of 3×3 grids (§1). This does not involve $t$.
- **(T3) Grid parity at each vertex.** Every vertex of an $\operatorname{srg}(99,14,1,2)$ lies in an odd number of 3×3 grids. This implies (T2), since $9 \cdot \#\text{grids} = \sum_v \#\text{grids through } v \equiv 99 \pmod 2$.

A lemma that reduces (T0) to a smaller explicit statement is also welcome.

## 6. Test graphs and what they show

There is no known graph with $k = 14$. The same setting exists for $\operatorname{srg}(2m^2+1, 2m, 1, 2)$: $m$ indices, $m(m-1)$ orbits, (U) and (S) with 12 replaced by $D = 2(m-1)$, rows with one entry 2 and $2m-4$ entries 1, and (Ue), (So) unchanged. Known examples:

- **Paley(9)** ($m = 2$): vertices $\mathbb{F}_9$, $x \sim y$ iff $x - y$ is a nonzero square. The involution is $x \mapsto -x$. Here $|K| = 1$.
- $\operatorname{srg}(243,22,1,2)$ ($m = 11$). The Berlekamp–van Lint–Seidel graph is the coset graph of the perfect ternary Golay code $[11,6,5]_3$. Its vertices are the $3^5$ cosets, two of them adjacent iff they differ by a vector of weight 1. The involutions are $x \mapsto 2c - x$. Three further graphs with these parameters, called $\Gamma'$, $\Gamma_3$ and $\Gamma_4$, have been published as edge lists, unrefereed (GitHub `amazing-source/strongly-regular-graphs-research`, CC BY 4.0). We can send all edge lists.

Observed on all 363 involutions with one fixed point of these five graphs (computed, not proved):

- $|K| \ge 1$ always. No test graph has $K = \emptyset$.
- At $m = 11$, $|K|$ is between 23 and 55.
- Every non-loop partner cycle has length 4 or 8.
- On all $9 + 4 \cdot 243 = 981$ vertices of the five graphs, the number of grids through the vertex is odd.

**Caveats.**

- In $\lambda = 1$ graphs with $\mu \ne 2$, such as the generalized quadrangles GQ(2,2) and GQ(2,4), the grid count per vertex is even. So (T3) would have to use $\mu = 2$.
- The test graphs have dense $K$. A step that holds on them may still fail at $m = 7$. Please say where $m = 7$ (i.e. $k = 14$) enters.

## 7. What does not work (do not repeat)

Twenty systematic directions (combinatorial, spectral, SDP, finite-field, mod-4, triangle/grid, apex-graph, and lattice-genus) have been tested and audited. None closes $K = \emptyset$. To avoid repeating closed dead ends, keep the following barriers in mind:

- **Local arguments.** The conditions around one or two orbits, up to about 9 orbits, are always satisfiable. The local configurations relevant to (T3) also occur in infinite graphs with $\lambda = 1$, $\mu = 2$. An argument must use $k = 14$ or global finiteness.
- **Linear relaxations, continuous LMIs, and SDPs.**
  - There are explicit $t$-invariant 0/1 matrices on $\Delta$ with $K = \emptyset$ and only Kneser partners satisfying (Ue), (So), and the partner structure (violating (U) and (S)), so pure LP/Farkas certificates cannot work.
  - All 109 $W(B_7)$-invariant Schur/Hadamard idempotents, Krein/Terwilliger parameters, and local LMIs (such as $5I + Q - Q_{\mathrm{loc}} \succeq 0$) are feasible (they fail to separate $K = \emptyset$ from the invariant/all-twin point; no Krein parameter vanishes).
  - The 4-line Flag algebra SDP at $m = 7$ with no $3\times 3$ grids anywhere in $G$ ($\gamma := \#\{\text{3×3 grids of } G\} = 0$) stays feasible across the full range of non-anchor grid-free counts $b \in [0, 1039.5]$ (even though the same SDP refutes grid-free Paley(9)).
  - The 3-point Bachoc–Vallentin spherical SDP on $S^{14}$ gives $N_{\mathrm{BV}} \le 126$ and remains feasible for the pinned $N = 42$ configuration of $M_{sQ}$.
- **Identities with a factor $(k-14)$, grids, and non-anchor triangles.**
  - Several natural identities carry a factor $(k-14)$ and vanish at $k = 14$.
  - Grid-perfection (§4.7) and the $m = 7$ triangle-neighbourhood equations for all 231 triangles become vacuous when $\gamma = 0$ and every triangle's induced 12-vertex neighbourhood graph $R_T$ is connected (a single 6-matching component, the all-`(6)` core). Nothing local forces a disconnected triangle neighbourhood.
  - Off-anchor grid counts $\sigma$ need not be even ($\Gamma_3$ and $\Gamma_4$ have frames with $\sigma = 1$), and $\sigma = 3$ survives 16-vertex spectral PSD checks.
- **Counts fixed by the parameters and extremal bounds.**
  - For edges, triangles, and induced $C_4, C_5, C_6$, the counts and their $t$-fixed parts are independent of $K$.
  - $t$-refined Reimbayev and extremal counts (involving $|K|$, star partners $E$, Kneser partners $\mathrm{Kn}$, and independence numbers $\alpha(\Delta) \le 21$) are consistent for every non-negative triple $(|K|, E, \mathrm{Kn})$ summing to $21$; mod-36 grid congruences only restate that $\#\text{grids}$ is even.
- **Finite-field ($\mathbb{F}_2, \mathbb{F}_3$), mod-4, and base-level reductions.**
  - $\mathbb{F}_2$-cohomology ($H_1(X;\mathbb{F}_2)$ is free over $\mathbb{F}_2[t]$), $\mathbb{F}_2$ Sylvester block-diagonalization of signs (always solvable for odd $m$), and $\mathbb{F}_3$-rank ($\operatorname{rank}_{\mathbb{F}_3}(NN^\top) = 55$) are blind to $K$.
  - Exact integer / mod-4 quadratic lifts of `(U)-(S)`, switching invariants, $\mathbb{F}_2$-rank of the rank-22 frame matrix $M' := \begin{pmatrix} 4I_7 & -g \\ -g^\top & 3I_{42} - S \end{pmatrix}$, mod-4 Schur rank of $M_{sQ}$, and the mate-averaged decomposition $(U_B, V_B, W_B)$ on the 21 bases $J(7,2)$ are all $K$-blind mod 4; every partner-cycle sign evaluates to $(-1)^\ell$ identically; degree-4 traces collapse to `(U)+(Ue)`.
- **Apex graph and invariant colourings (Target T1).**
  - In the test graphs, $\operatorname{Aut}(G)_a$ rotates every partner cycle by an odd step, so (T1) cannot follow from an $\operatorname{Aut}(G)_a$-invariant 2-colouring or sign.
  - Abstract 21-cycle apex digraphs exist satisfying all proved apex/exclusivity laws; the 2-adic $E_3$ mod-8 parity lead cancels identically.
- **Spectra, characters, and global lattice/genus invariants.**
  - Spectra and characters of $Q$, $S$, and $t$ are consistent (§4.8).
  - Global 2-, 3-, 7-, and 11-adic genus symbols, Hasse–Witt invariants, dim-15/16 even-frame unimodular gluing (where dual $\min \|w\|^2 \ge 8$, rising to $\ge 12$ in the all-Kneser mate-even core), rank-24 theta/shadow/degree-$\le 4$ harmonic LP bounds with $K_2 = \sqrt{7}\mathbb{Z}^2$, and root-bound filtering on Borcherds' 156 odd unimodular lattices are all feasible without an explicit search; moreover the odd eigenlattice depends only on $S$ (locally $K$-blind).
  - *Note on what 7-adic oddity and rational-congruence / Hasse–Witt invariants do give (already formally proved in Lean 4, Notes 81–84):* on the rank-22 odd eigenlattice $N = \operatorname{im}_{\mathbb{Z}}(M')$, the characteristic vector $w = M'(0^7, 1^{42})$ satisfies $B(w, w) = 126 - \mathbf{1}^\top S \mathbf{1} \equiv 2 \pmod 8$ directly from `(S)`. Together with formalized Milgram's formula and van der Blij's theorem (avoiding external oddity citations and $\mathbb{Z}_7$ Jordan splitting), this unconditionally forces $\operatorname{rank}_{\mathbb{F}_7}(M_{sS}) \le 13$ (odd), quadratic-residue determinant at rank 13 (`R13+Leg`), rank $\le 2$ and quadratic-residue $2 \times 2$ minors on the mod-49 Schur complement (`Leg49`, `Rank2_49`, both at rank 13 and at rank 12 via $O(49)$ invariance), and odd 7-adic valuation (`Val7_Odd`: $7^{2k} \mid \implies 7^{2k+1} \mid$, including diagonal and degenerate pairs) at rank 13. On 2026-12-05 (Notes 82–84), eight further Lean 4 modules (`Corank0SqBridge`, `MsSExactSquare`, `MsSHasse2Adic`, `MsSHasseW15Bridge`, `BareissTelescoping`, `HasseWittInvariance`, `HilbertReciprocity`, `HilbertReciprocityW15`; 151 public theorems, **PROVED (classical)** except 4 choice-free helpers) additionally proved: (i) prime-to-$\lambda$ square and mate-pair Sylvester cuts (`Corank0_Sq`, `Sylvester2_Mate`), (ii) every $15\times 15$ principal minor of $M_{sS}$ is an exact integer square (`msS_minor_isSquare`), and (iii) via Witt chain equivalence, Hasse–Witt rational-congruence invariance, and Hilbert reciprocity, every nonsingular 15-pivot (corank 0) and 14-pivot (corank 1) of $M_{sS}$ satisfies the exact Bareiss-telescoped `W15` Hasse-invariant equation at **every prime $p$** ($c_p = -1$ for $p \in \{2, 7\}$, $+1$ otherwise). In the clean-room exact-GMP search engine (`engine2_d1_v5`, **EXPLORED**, Gate 0 55,737/55,737 vs `qf.py`), these cuts achieve $46.3\times$ fewer nodes ($37.6\times$ wall speedup on `cal24` `star` + `single_arc`), but none yields a standalone refutation without search.
- **Additional bounded probes closed as dead ends (2026-12-05, Notes 83–84, EXPLORED).**
  - **Higher-order coupled $(Q,S)$ injective-moment + PSD relaxation (level 4 / 4 orbits, inspired by `openai/math` Family 266a):** $W(B_m)$-invariant coupled $(Q,S)$ distributions with exact finite-size contractions, localised spectral PSD blocks, flag blocks, and a 2,584-dim edge-moment block pass all positive controls and refute $m=2$ ($K=\emptyset$) and $m=3,4,5$ with exact rational Farkas certificates, yet remain **feasible** on $m=7$ `kneser0_noC4` with an exact rational witness (0 residual on all 2,523/3,339/6,968 equations, all 45 full PSD blocks $\lambda_{\min} \ge -4.9\times 10^{-14}$ float); $(Q,S)$ coupling tightens 0 level-3 $Q$-marginals.
  - **Symbolic / generic Edmonds-matrix rank and matching look-ahead (inspired by Family 173):** generic rank, Edmonds/Tutte matching, König–Hall, and pinned $(S_o)/(U_e)$ look-ahead are uniformly saturated and $K$-blind across 363 controls and `r00` single-line blocks.
  - **Retraction on $3K_2$ partner 3-cycles (Note 82 §6):** an earlier zero-survivor probe (`check_3k2_on_438.cpp`) had a global-projector overwrite bug (`GPROJ[t]`); with the fixed script, 18-orbit survivors exist under PSD, so the $3K_2$ conjecture remains **PENDING**.
- **The true remaining wall (where to aim).**
  - By a line-type hierarchy (`star < single_arc < kneser0_C4 < kneser0_noC4`, already formally proved in Lean 4), the symmetry group $W(B_7)$ places a globally minimal line on line $0$, isolating the hardest remaining class `kneser0_noC4`. Every tested non-search method becomes consistent or vacuous in the **all-Kneser, mate-nonadjacent, $C_4$-free-per-line, grid-free core**: $K = \emptyset$, no star partners ($e(O^*) \cap e(O) = \emptyset$ for all $O$), no mate adjacencies ($Q(O, \bar O) = 0$ for all $O$, so $\sum_W Q(O,W)Q(W,\bar O) = 2$ and $\sum_W S(O,W)S(W,\bar O) = 0$ globally), no $Q = 1$ $4$-cycle inside any 12-orbit line, no $3\times 3$ grids anywhere in $G$ ($\gamma = 0$), and all 231 triangle neighbourhoods connected. Any new argument should be stress-tested immediately against this core: if it vanishes when $K = \emptyset$, $E = 0$, $Q(O,\bar O) = 0$, no per-line $Q = 1$ $C_4$, and $\gamma = 0$, it will not close the problem.

## 8. Excluded methods

Please do not use Borcherds-type classifications of odd unimodular lattices, tight-frame / lattice-embedding searches, or discriminant-group / 7-adic oddity arguments on eigenlattices. An unrefereed preprint already pursues the lattice route for (H), our own checks (§7) confirmed that global genus/theta/shadow invariants do not close $K = \emptyset$ without search anyway, and the usable 7-adic oddity/Schur obstructions (`R13`, `R13+Leg`, `Leg49`, `Rank2_49`, `Val7_Odd`) are already completely formalized in Lean 4. We are looking for an independent argument — or a structural reduction of the all-Kneser, $Q(O,\bar O) = 0$, per-line-$C_4$-free, $\gamma = 0$ core — that avoids lattice classifications altogether.

## 9. What we would like back

A statement with a proof, or an explicit reduction of (T0), (T1), (T2), or the all-Kneser / $Q(O,\bar O) = 0$ / per-line-$C_4$-free / $\gamma = 0$ core to a smaller statement. For each step, please say whether it uses only (U), (Ue), (S), (So) and $K = \emptyset$, or a graph-level fact about $\operatorname{srg}(99,14,1,2)$, say where $k = 14$ enters, and verify that the step does not become vacuous on the all-Kneser, $Q(O,\bar O) = 0$, per-line-$C_4$-free, grid-free core. We will check every step against the definitions above and against the test graphs before formalizing.