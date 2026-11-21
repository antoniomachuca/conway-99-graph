# Path 47. Minimum degree 1 in \(K\) would give \(|K| \ge 4\)

Date: 2026-11-02. Branch `feat/hz2-cube-and-conquer`. No SAT run. The external disk
`/Volumes/Untitled` is mounted; it was not used, because the step that remains is
not a finite search.

Status of hZ2: **PENDING**. Status of \(|K| \ge 4\): **PENDING**.
Status of “no isolated line”: **PENDING**. Corrected 2026-11-02 after the
audit of the first draft: minimum degree at least 1 implies \(|K| \ge 4\), and
the converse is false.

## Short answer

Theorem P′ says that the grid graph \(K\) on the seven lines through the fixed
vertex has maximum degree at most 2. If \(K\) also has minimum degree at least
1, the degree sum is even and at least 7, so it is at least 8 and \(|K| \ge 4\).

The converse is false. Eleven types have \(|K| \ge 4\) and an isolated vertex:
r08, r09, r10, r11, r12, r14, r16, r17, r18, r21 and r25. Minimum degree at
least 1 is stronger than \(|K| \ge 4\).

The eight open types r00–r07 all have an isolated vertex, so the stronger
statement removes them. Every graph on seven vertices with minimum degree at
least 1 and maximum degree at most 2 is one of ten graphs, and each of those
ten is a row of note 31 marked `s VERIFIED`. The two unsettled rows, r10
(\(P_5\)) and r12 (\(2P_3\)), both have an isolated vertex, so a proof of
minimum degree at least 1 does not depend on them.

The missing step is \(\delta(\Delta) \ge 1\) for each of the seven lines
through the fixed vertex. The same inequality for every triangle of an
\(\operatorname{srg}(99,14,1,2)\), with no involution in the statement, is the
form that does not use the repository’s notation. On the controls every
triangle has \(\delta \ge 1\). That check is **EXPLORED**. It is not a proof
at \(k = 14\).

## 1. The degree sum

Let \(K\) be a graph on 7 vertices with maximum degree at most 2 and minimum
degree at least 1. The sum of the degrees is \(2|K|\). It is at least 7, and it
is even, so it is at least 8. Hence \(|K| \ge 4\).

The same count excludes every open type:

| type | \(K\) | isolated vertices |
|---|---|---|
| r00 | \(\emptyset\) | 7 |
| r01 | \(P_2\) | 5 |
| r02 | \(P_3\) | 4 |
| r03 | \(2P_2\) | 3 |
| r04 | \(C_3\) | 4 |
| r05 | \(P_4\) | 3 |
| r06 | \(P_2{+}P_3\) | 2 |
| r07 | \(3P_2\) | 1 |

If the minimum degree is at least 1, the components are paths of at least one
edge and cycles, and they cover all seven vertices. The list is \(C_7\), \(P_7\),
\(C_5{\cup}P_2\), \(P_5{\cup}P_2\), \(C_4{\cup}C_3\), \(C_4{\cup}P_3\),
\(P_4{\cup}C_3\), \(P_4{\cup}P_3\), \(C_3{\cup}2P_2\), \(P_3{\cup}2P_2\).
In the numbering of note 31 these are r28, r26, r24, r19, r27, r23, r22, r20,
r15, r13. Each of those rows is marked `s VERIFIED`. This note did not re-run
drat-trim.

Hand proof of the degree sum, from Theorem P′ together with the definition of
\(K\). The certificate citations are as in note 31.

## 2. What minimum degree 1 means

For a triangle \(\Delta\), write \(\delta(\Delta)\) for the number of grids
\(K_3\square K_3\) that contain \(\Delta\). At a vertex \(x\) of \(\Delta\), this
is the degree of the corresponding vertex of the grid graph at \(x\). The three
vertices of \(\Delta\) give the same number: a grid that contains \(\Delta\)
contains exactly one further line of the grid graph at each of those vertices.

Minimum degree at least 1 at the fixed vertex \(a\) is the statement
\(\delta(\Delta) \ge 1\) for each of the seven lines through \(a\).

## 3. The link of a triangle

Let \(\Delta = \{A,B,C\}\) be any triangle in an \(\operatorname{srg}(n,k,1,2)\).
Write \(X_A = N(A)\setminus\Delta\), and likewise \(X_B\), \(X_C\). These three
sets are disjoint: an outside vertex has at most one neighbour in \(\Delta\),
because an edge of \(\Delta\) already has its unique common neighbour inside
\(\Delta\). Each has size \(k-2\). The induced subgraph on each is a matching
of \((k-2)/2\) edges, the other lines through that vertex of \(\Delta\).

For \(P \in X_A\) the vertices \(B\) and \(P\) are non-adjacent and have \(A\) as
one common neighbour. The other common neighbour \(f_{AB}(P)\) lies in \(X_B\).
The map \(f_{AB}: X_A \to X_B\) is a bijection, and it is the entire bipartite
graph between \(X_A\) and \(X_B\): each vertex of \(X_A\) has exactly one
neighbour in \(X_B\). The same holds for the other pairs of parts.
\(f_{BA} = f_{AB}^{-1}\).

The induced subgraph on \(X_A \cup X_B \cup X_C\) is therefore cubic. Its edges
are the three within-matchings and the three between-matchings. A triangle in
this subgraph uses one vertex from each part. Such a triangle is a fixed point
of the monodromy

\[
\mu = f_{AC}^{-1}\circ f_{BC}\circ f_{AB}
\]

on \(X_A\): \(\mu(P) = P\) if and only if \(f_{AB}(P)\) is adjacent to
\(f_{AC}(P)\).

Each fixed point of \(\mu\) is one transversal triangle, and that triangle is
the second triangle of a prism which has \(\Delta\) as its first. A grid
through \(\Delta\) contains two such prisms. A prism on \(\Delta\) that lies in
no grid contributes one. Writing \(b(\Delta)\) for the number of those bare
prisms,

\[
\operatorname{fix}(\mu) = 2\delta(\Delta) + b(\Delta).
\]

A fixed point of \(\mu\) is a grid through \(\Delta\) only in the case
\(b(\Delta) = 0\). That case is not proved. Section 4 records where the
controls have \(b(\Delta) = 0\) and where they do not.

The vertices outside \(\Delta \cup X_A \cup X_B \cup X_C\) form a set \(W\) of
size \((k-2)(k-4)/2\). At \(k = 14\) this is 60. Each \(w \in W\) is
non-adjacent to \(A\), so both of its common neighbours with \(A\) lie in
\(X_A\). Those two vertices are not adjacent: the only edges inside \(X_A\) are
the matching edges, and each matching edge already has \(A\) as its unique
common neighbour. The same holds for \(B\) and \(C\). So every vertex of \(W\)
has exactly two neighbours in each of \(X_A\), \(X_B\), \(X_C\), and the
remaining \(k-6\) neighbours in \(W\).

This is the partition used for \(k = 6\) in Reimbayev, arXiv:2511.06569. The
count there that produces triangles inside \(W \times (X_A)\) does not survive
\(\lambda = 1\): the two neighbours in \(X_A\) are a non-edge. On both
\(k = 22\) graphs checked below, all 180 vertices of \(W\) meet \(X_A\) in a
non-edge.

## 4. Controls

Every triangle of every control graph has \(\delta \ge 1\). The histograms are
the “grids per line” tables of note 36, recomputed from the edge lists.

| graph | \(k\) | \(\delta\) histogram | minimum |
|---|---|---|---|
| Paley(9) | 4 | \(1\) on all 6 triangles | 1 |
| \(\Gamma'\) | 22 | \(1{:}\,240,\ 2{:}\,540,\ 10{:}\,111\) | 1 |
| \(\Gamma_3\) | 22 | \(2{:}\,162,\ 4{:}\,648,\ 10{:}\,81\) | 2 |
| \(\Gamma_4\) | 22 | \(4{:}\,324,\ 6{:}\,486,\ 10{:}\,81\) | 4 |
| BvLS | 22 | \(10\) on all 891 triangles | 10 |

The equality \(\operatorname{fix}(\mu) = 2\delta\) holds on all 6 triangles of
Paley(9) and all 891 triangles of \(\Gamma'\). It also holds on all 891
triangles of BvLS, where every triangle has \(\delta = 10\) and
\(\operatorname{fix}(\mu) = 20\).

It fails on \(\Gamma_3\) and on \(\Gamma_4\):

- On \(\Gamma_3\), 432 triangles have \(\delta = 4\), \(b(\Delta) = 2\) and
  \(\operatorname{fix}(\mu) = 10\), so the excess is 2. The other 459 have excess
  0: \(\delta = 2\) on 162, \(\delta = 4\) on 216 and \(\delta = 10\) on 81.
- On \(\Gamma_4\), 216 triangles have \(\delta = 4\), \(b(\Delta) = 6\) and
  \(\operatorname{fix}(\mu) = 14\), so the excess is 6. The other 675 have excess
  0: \(\delta = 4\) on 108, \(\delta = 6\) on 486 and \(\delta = 10\) on 81.

The first draft of this note did not include \(\Gamma_4\) or BvLS in the
monodromy check. Until 2026-11-21 this note also stated that
\(\operatorname{fix}(\mu) = 2\delta\) held on all of \(\Gamma_3\). That was wrong.
Note 62 recorded the correction, and so does the census
`scratch/noiso_opus_20261121/mono_census.out` (EXPLORED, single
implementation). Both show the 432 triangles above. This agrees with
\(b = 432\) on \(\Gamma_3\) in note 41 §7.2 and with
\(\operatorname{fix}(\mu) = 2\delta + b(\Delta)\). The failures on \(\Gamma_3\)
and \(\Gamma_4\) are the reason \(\operatorname{fix}(\mu) = 2\delta\) is not a
general identity.

A minimum of 1 is sharp. It is attained by every triangle of Paley(9) and by
240 triangles of \(\Gamma'\). A proof of \(\delta \ge 1\) has to allow equality.
It cannot use a step that fails on those triangles.

The grid graph at every vertex of these five graphs is connected, and its
maximum degree is \(k/2 - 1\). At the fixed vertex of a \(k = 14\) involution
the maximum is at most 2, so a line of degree 6 is already forbidden by
Theorem P′. A connected graph on 7 vertices with maximum degree at most 2 is
\(P_7\) or \(C_7\), which are r26 and r28. That is two graphs, not the list in
§1. The list in §1 also contains disconnected graphs, for example
\(P_3 \cup 2P_2\).

## 5. What remains

The target is \(\delta(\Delta) \ge 1\) for each of the seven lines through
\(a\). With Theorem P′ and §1 this gives \(|K| \ge 4\), and with the ten
certificates of §1 it gives hZ2.

The monodromy splits that target into two open pieces, and neither piece
alone is enough:

- \(\operatorname{fix}(\mu) \ge 1\): some prism has \(\Delta\) as one triangle;
- \(b(\Delta) = 0\): every such prism lies in a grid.

A fixed point of \(\mu\) is a prism on \(\Delta\). It is a grid only when
\(b(\Delta) = 0\). On \(\Gamma_4\), 216 triangles have \(b(\Delta) = 6\).

The t-free form of the target is: every triangle of an
\(\operatorname{srg}(99,14,1,2)\) lies in a \(3 \times 3\) grid.

The quotient traces of note 46 do not see this fixed point: they cancel for
every value of \(\kappa_1 + 2|K|\). The saturation arguments
(`noTwin`, `noTwoTwin`, Theorem P) need kind-2 pairs already present. An
isolated line is the case with none on that line.

No SAT encoding of the monodromy was run. A search over the full residual CNF
is the computation notes 44 and 45 already found too large.

## 6. Status

| item | state |
|---|---|
| hZ2 | PENDING |
| \(\|K\| \ge 4\) | PENDING |
| no isolated line (minimum degree of \(K\) at least 1) | PENDING; implies \(\|K\| \ge 4\), and the converse is false (eleven types, § short answer) |
| minimum degree \(\ge 1\) and \(\Delta \le 2\) on 7 vertices imply \(\|K\| \ge 4\) | hand proof |
| the ten types in that class are the VERIFIED rows of note 31 listed in §1 | citation of note 31; drat-trim not re-run |
| link of a triangle: three bijections, cubic induced subgraph, monodromy | hand proof from \(\lambda = 1\), \(\mu = 2\) |
| \(\operatorname{fix}(\mu) = 2\delta + b(\Delta)\) | hand proof from the link in §3 |
| \(\operatorname{fix}(\mu) = 2\delta\), i.e. \(b(\Delta) = 0\) | false on 432 triangles of \(\Gamma_3\) (excess 2) and 216 triangles of \(\Gamma_4\) (excess 6); holds on Paley(9), \(\Gamma'\), BvLS, the other 459 triangles of \(\Gamma_3\) and the other 675 of \(\Gamma_4\) (corrected 2026-11-21). EXPLORED |
| \(\delta \ge 1\) for every triangle, hence no isolated line through \(a\) | EXPLORED on the controls; PENDING at \(k = 14\) |
| Reimbayev’s \(k = 6\) count of triangles through \(W\) | does not transfer; the two neighbours in \(X_A\) are a non-edge |
