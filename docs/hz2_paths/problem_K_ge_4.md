# Problem statement: no isolated line through the fixed vertex

Date: 2026-11-01. Headline replaced 2026-11-02. For an expert or a research agent. Status of the question: **PENDING**.

## The question

Let $G$ be a strongly regular graph with parameters $(99, 14, 1, 2)$ (Conway's 99-graph; its existence is open). Let $t \in \mathrm{Aut}(G)$ be an involution with exactly one fixed vertex $a$.

- Since $\lambda = 1$, $N(a)$ is a perfect matching of 7 edges, so there are 7 lines (triangles) through $a$. $t$ fixes each line through $a$ and swaps its two other vertices.
- Two lines through $a$ can span an induced $3 \times 3$ grid $K_3 \square K_3$ (rook graph). Let $K$ be the graph on the 7 lines whose edges are these pairs. Note 22 §1.2 shows that they are exactly the "kind-2" pairs of the quotient.

**Show that $K$ has no isolated vertex.** Each of the 7 lines through $a$ lies in at least one $3 \times 3$ grid.

The same question with no involution: every triangle of an $\operatorname{srg}(99,14,1,2)$ lies in a $3 \times 3$ grid.

## Why it matters

hZ2 ("no involution of $G$ has exactly one fixed vertex") together with the order-11 exclusion hP11 gives $\mathrm{Aut}(G) = \{1\}$ (`conway_aut_trivial_of_hZ2_hP11`). Since 2026-11-24 order 11 is excluded in the kernel, and hZ2 alone gives it (`conway_aut_trivial_of_hZ2`).

Theorem P′ gives $K$ maximum degree at most 2. On 7 vertices, minimum degree at least 1 then forces the degree sum to be even and at least 7, hence at least 8, so $|K| \ge 4$ (note 47). The converse is false. Eleven types have $|K| \ge 4$ and an isolated vertex: r08, r09, r10, r11, r12, r14, r16, r17, r18, r21, r25.

The graphs on 7 vertices with minimum degree at least 1 and maximum degree at most 2 are ten, and each is a row of note 31 with drat-trim `s VERIFIED`: r13, r15, r19, r20, r22, r23, r24, r26, r27, r28. So "no isolated line" closes hZ2 using only those ten certificates. It does not use r10 or r12, nor the other eleven types with $|K| \ge 4$ that have an isolated line.

The eight types with $|K| \le 3$ (r00 $\emptyset$, r01 $P_2$, r02 $P_3$, r03 $2P_2$, r04 $C_3$, r05 $P_4$, r06 $P_2{+}P_3$, r07 $3P_2$) all have an isolated vertex, so they fall under the same statement. Note 31 records every type with $|K| \ge 4$, r08–r28, as PROVED at CNF scope, including the reruns of r10 ($P_5$) and r12 ($2P_3$). Those two reruns were not re-executed here. The isolated-line statement still uses only the ten certificates listed above.

Under the monodromy of note 47, the open step is $\delta(\Delta) \ge 1$. A fixed point of $\mu$ is a prism on $\Delta$, not yet a grid: $\operatorname{fix}(\mu) = 2\delta(\Delta) + b(\Delta)$, and $b(\Delta) = 0$ is separate. On $\Gamma_4$, 216 triangles have $b(\Delta) = 6$.

## What is already proved (Lean, choice-free, axioms [propext, Quot.sound])

- **Theorem P′** (`Z2Q0Deg3.noKDeg3`): $K$ has maximum degree $\le 2$. So $|K| \le 7$. The question above is the minimum degree, which is stronger than $|K| \ge 4$.
- **Theorem P** (`Z2NoTwinEdge.noTwinEdge`): no line through $a$ has all six of its pairs of kind 2.
- `noTwin`: not all 21 pairs are of kind 2. `noTwoTwin`: no two quotient-twin edges.
- **S1** (`sB_oneK`): saturation at a kind-2 pair. This is the $k = 14$ case of the grid lemma: every vertex outside a $3\times 3$ grid has at most one neighbour in it, and exactly $(k-4)(k-14)/2$ outside vertices have none.
- `Z2Twist.no_twist`, `noBlockUnion3`, BL1/BL2, and the partner structure (`Z2Partner`).

Every saturation argument above runs the same way: a common-neighbour count is odd, and pairing along kind-2 pairs makes it even. With at most three kind-2 pairs, there are too few saturated pairs for the pairing to run (note 46 §5).

## What is excluded

hZ2 must stay independent of Djematene's order-2 draft. Do not use odd eigenlattices, discriminant groups, 7-adic or $\det$-$N$ arguments, tight frames, lattice embeddings, or Borcherds-type constructions.

## What has been tried and gives nothing

- **Local laws** (notes 22, 23, 36–40). These are the line law, the block law, block-union parity, and one- and two-anchor systems checked over $\mathbb{Q}$, GF(2), mod 4, by LP, by star laws and by Schoenberg PSD. All are consistent on the sparse types. The useful identities carry a factor $(k - 14)$, which vanishes at $k = 14$.
- **Orbit counting** (note 41). The families whose counts are fixed by $(n, k, \lambda, \mu)$ are edges, triangles, induced $C_4$, induced $C_5$ and induced $C_6$ up to $n_3$. For all of them the $t$-fixed side does not depend on $|K|$. Grids give $\#\text{grids} \equiv |K| \pmod 2$, but $\#\text{grids}$ is not fixed by the parameters.
- **Quotient spectrum** (note 46). $Q$ has spectrum $12^1, (-2)^6, 3^{20}, (-4)^{15}$. The projector trace against the mate swap reduces to an identity in $s = \kappa_1 + 2|K|$ that holds for every integer $s$. The mate swap does not commute with $Q$ on the controls.
- **Cutting planes** (note 43). No untwisted class was refuted. The k3 negative control passed only through the separator, not through RoundingSat.
- **Computation** (notes 44, 45). Cube-and-conquer gives no usable CPU-hour total for r00–r07, and the custom-search prototype was a no-go.

## Where a proof would have to sit

Combine Reimbayev's identity $3n_1 + n_3 = nk(k-2)/4 = 4158$ (arXiv:2409.10620) with two counts:

- $n_1 = 6\,\#\text{grids} + b$, where $n_1$ is the number of prisms $K_3 \square K_2$ and $b$ the number of prisms that lie in no grid;
- $\#\text{grids} = |K| + 2\gamma$ at $k = 14$, where $\gamma$ is the number of $t$-orbits of grids that miss $a$.

Together they give (note 46 §5, hand derivation)

$$|K| + 2\gamma = 231 - \frac{3b + n_3}{18}.$$

$|K| \ge 4$ follows from any upper bound $2\gamma + (3b + n_3)/18 \le 227$. Such a bound would have to come from a $k = 14$ saturation argument that works when kind-2 pairs are sparse. The defects $b$, $n_3$ and $\gamma$ are not bounded by anything known. That identity controls $|K| + 2\gamma$. It does not control the minimum degree of $K$. The route to "no isolated line" is $\delta(\Delta) \ge 1$, note 47.

## Controls

There is no known graph at $k = 14$. Paley(9) ($k = 4$) has $|K| = 1$, which is the maximum there. The $k = 22$ graphs have dense $K$: Γ₃ has 23, Γ₄ has 31, and BvLS and Γ′ have 55. Theorem P′ fails at $k = 22$, so these values are not evidence for $k = 14$. Any proposed argument should be tested on them for the $k$-dependence of each step.

## Repository pointers

- Notes: `docs/hz2_paths/22, 23, 31, 35, 36–47`. The degree sum and the list of ten graphs are note 47.
- Bridge: `noInvolution_of_ktype_nf_mixed` (`Conway/Z2KTypeNFData.lean:131`), PROVED (choice-free) as an implication. It consumes CNF refutations. A Lean proof that $K$ has no isolated vertex, plus the ten certificates r13, r15, r19, r20, r22, r23, r24, r26, r27, r28, gives hZ2. It does not need the refutations of r08–r12, r14, r16–r18, r21 or r25.
