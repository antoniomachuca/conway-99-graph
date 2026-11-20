# Path 48. The link of a triangle does not force a grid

Date: 2026-11-02. Branch `feat/hz2-cube-and-conquer`. No SAT run, no Lean file.
The question is the one in `problem_K_ge_4.md`: no isolated line. Status: **PENDING**.
There is no Lean demonstration of \(\delta(\Delta) \ge 1\), of \(|K| \ge 4\), or of hZ2.

## Short answer

Two structures that look as if they might force a grid through a given triangle do not.

1. The partition of \(V(G)\) into the triangle \(\Delta\), the link \(X = X_A \cup X_B \cup X_C\), and the far set \(W\) is equitable. Its quotient matrix depends only on \(k\). At \(k = 14\) the eigenvalues are \(14\), \(3\) and \(-4\), the spectrum of the graph. The partition does not see \(\delta(\Delta)\).
2. Inside the link, the \(\lambda\) and \(\mu\) counts do not forbid \(\delta(\Delta) = 0\). A random cubic graph of the link shape on three parts of size 12 satisfies the internal common-neighbour bounds in 1601 of 2000 draws (`scripts/z2_note48/link.py`, seed 1; log `scripts/z2_note48/link.log`). The edge bounds and the same-part bounds hold on every draw. Only non-edges with ends in different parts are tested. The draws are not residuals of a strongly regular graph. They show that the obstruction, if it exists, uses vertices outside the link.

A third count, checked on the controls only, is recorded because a proof of it would be a proof of \(\delta \ge 1\). It is not proved.

## 1. The equitable partition

Let \(\Delta = \{A,B,C\}\) and let \(X_A, X_B, X_C, W\) be as in note 47 §3. Put \(X = X_A \cup X_B \cup X_C\).

Every vertex of \(\Delta\) has 2 neighbours in \(\Delta\), \(k-2\) neighbours in \(X\), and none in \(W\).
Every vertex of \(X\) has 1 neighbour in \(\Delta\), 3 neighbours in \(X\), and \(k-4\) neighbours in \(W\).
Every vertex of \(W\) has no neighbour in \(\Delta\), 6 neighbours in \(X\), and \(k-6\) neighbours in \(W\).

The three rows are constant, so the partition is equitable. The quotient matrix is

\[
\begin{pmatrix}
2 & k-2 & 0 \\
1 & 3 & k-4 \\
0 & 6 & k-6
\end{pmatrix}.
\]

Its characteristic polynomial is \((x - k)(x^2 + x - (k - 2))\). The roots are \(k\) and the two nontrivial eigenvalues of any \(\operatorname{srg}\) with \(\lambda = 1\) and \(\mu = 2\). At \(k = 14\) they are \(14\), \(3\) and \(-4\). Interlacing is an equality. It holds for every value of \(\delta(\Delta)\), including 0.

Checked on one triangle of \(\Gamma'\): the three cells have neighbour-count signatures \((2,20,0)\), \((1,3,18)\) and \((0,6,16)\), constant on each cell. That is the same matrix at \(k = 22\). **EXPLORED** for the check; the constancy of the rows is a hand proof from \(\lambda = 1\) and \(\mu = 2\).

## 2. Internal common neighbours in the link

Label the three parts by a set \(Z\) of size \(k-2\), as in note 47. The induced subgraph is cubic. The sample draws three within-part fixed-point-free involutions \(\tau_A, \tau_B, \tau_C\) and one permutation for the matching from the \(B\)-part to the \(C\)-part. The matchings from \(A\) to \(B\) and from \(A\) to \(C\) are the identity on these labels.

For \(k = 14\), \(|Z| = 12\). The script `scripts/z2_note48/link.py 1 2000` writes `scripts/z2_note48/link.log`. Of 2000 draws, 1601 have no pair inside the 36 vertices with too many common neighbours. The other 399 fail only on a non-edge with ends in different parts. On every draw, a same-part edge has no common neighbour inside the link, a cross edge has at most one, and a same-part non-edge has at most one. Those three bounds are forced by the cubic construction. They are not a test of a random draw.

A draw is not a subgraph of a strongly regular graph. The test only says that forbidding \(\delta(\Delta) = 0\) needs an argument outside the link. Hand enumeration of the 36 vertices was not done. The sample is **EXPLORED**.

## 3. Three matching numbers

For two parts \(X, Y\), \(r_{XY}\) is the number of edges of \(\tau_X\) that the bijection \(f_{XY}\) of note 47 sends onto edges of \(\tau_Y\). The pattern of a triangle is the multiset \(\{r_{AB}, r_{AC}, r_{BC}\}\). It does not depend on which vertex of \(\Delta\) is called \(A\).

A grid through \(\Delta\) is an edge counted by all three of these numbers, with the cross bit on, so \(\delta(\Delta) \le \min(r_{AB}, r_{AC}, r_{BC})\).

The graphs are rebuilt from one record per graph in `~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl` (the q0 control cache, 363 involutions). The script is `scripts/z2_note48/matchings.py`. The log is `scripts/z2_note48/matchings.log`. Each rebuilt graph passes degree, \(\lambda = 1\) and \(\mu = 2\).

| graph | \(\delta\) | multiset \(\{r_{AB}, r_{AC}, r_{BC}\}\) | triangles |
|---|---|---|---|
| Paley(9) | 1 | \(\{1,1,1\}\) | 6 |
| \(\Gamma'\) | 1 | \(\{1,1,1\}\) | 240 |
| \(\Gamma'\) | 2 | \(\{2,2,2\}\) | 540 |
| \(\Gamma'\) | 10 | \(\{10,10,10\}\) | 111 |
| \(\Gamma_3\) | 2 | \(\{2,6,6\}\) | 108 |
| \(\Gamma_3\) | 2 | \(\{2,2,10\}\) | 54 |
| \(\Gamma_3\) | 4 | \(\{4,4,4\}\) | 648 |
| \(\Gamma_3\) | 10 | \(\{10,10,10\}\) | 81 |
| \(\Gamma_4\) | 4 | \(\{4,4,4\}\) | 324 |
| \(\Gamma_4\) | 6 | \(\{6,6,10\}\) | 486 |
| \(\Gamma_4\) | 10 | \(\{10,10,10\}\) | 81 |
| BvLS | 10 | \(\{10,10,10\}\) | 891 |

In every row the minimum of the three numbers equals \(\delta\). There is no \(\Gamma_3\) triangle with multiset \(\{2,2,2\}\), and no \(\Gamma_4\) triangle with multiset \(\{6,6,6\}\). A single entry can be strictly larger than \(\delta\): on \(\Gamma_3\), 54 triangles of degree 2 have multiset \(\{2,2,10\}\). An edge shared by two of the matchings need not be a grid.

A second reading of \(r_{BC}\), the number of common edges after \(\tau_B\) and \(\tau_C\) are both moved onto \(X_A\), differs from the direct count on 20 triangles of \(\Gamma_3\) and 188 triangles of \(\Gamma_4\). On those triangles the minimum is still \(\delta\). The log records both comparisons as 0 failures of \(\min = \delta\).

**EXPLORED.** A proof that the minimum equals \(\delta\), together with a proof that the minimum is at least 1, would be \(\delta \ge 1\). Neither half is proved.

## 4. A bijection that still does not force a grid

This is a later pass, 2026-11-02. It is a hand proof from \(\lambda = 1\) and \(\mu = 2\). It does not use the controls, and it does not use \(k = 14\).

The non-edges of \(X_A\) are in bijection with \(W\). Both sets have size \((k-2)(k-4)/2\). The map sends a non-edge \(\{P,Q\}\) to its second common neighbour. \(A\) is already one common neighbour. The second is not in \(\Delta\), not in \(X_A\), and not in \(X_B\) or \(X_C\): a vertex of \(X_B\) has only one neighbour in \(X_A\). So the second common neighbour lies in \(W\), and it is unique. In the other direction, the two neighbours of any \(w \in W\) in \(X_A\) are a non-edge, because a matching edge of \(X_A\) already has \(A\) as its only common neighbour. The two maps are inverse.

The same bijection holds for \(X_B\) and for \(X_C\).

Let \(r_{AB}\) be as in §3, and let \(N_{AB}\) be the number of non-edges of \(X_A\) that \(f_{AB}\) sends to edges of \(X_B\). Each edge of \(\tau_B\) has a unique preimage pair under \(f_{AB}\). These preimage pairs partition \(X_A\). A preimage pair is either an edge of \(\tau_A\) or a non-edge. Therefore

\[
r_{AB} + N_{AB} = \frac{k-2}{2}.
\]

If \(r_{AB} = 0\), the preimage of \(\tau_B\) is a perfect matching of \(X_A\) disjoint from \(\tau_A\). The same applies to the other pairs of parts. If in addition the explored equality \(\delta = \min(r_{AB}, r_{AC}, r_{BC})\) holds, then \(\delta(\Delta) = 0\) means the three pulled-back matchings are pairwise disjoint. Three pairwise disjoint perfect matchings of a set of size \(k-2\) exist as soon as \(k-2 \ge 4\): their union is a cubic graph. At \(k = 14\) the set has size 12. The bijection does not forbid that cubic graph, and §2 says the link does not forbid it either.

So this route rewrites \(\delta(\Delta) = 0\) as the existence of three pairwise disjoint perfect matchings inside the link, conditional on the equality in §3. It does not rule that existence out.

## 5. Status

| item | state |
|---|---|
| hZ2, \(\|K\| \ge 4\), no isolated line, \(\delta \ge 1\) | PENDING |
| equitable partition and its \(k = 14\) eigenvalues | hand proof; one \(\Gamma'\) check EXPLORED |
| internal counts on a random 12+12+12 link | EXPLORED, `scripts/z2_note48/link.log`, 1601/2000 draws; edge and same-part bounds hold on every draw; cross non-edges are the only test; they do not forbid \(\delta = 0\) |
| \(\delta = \min(r_{AB}, r_{AC}, r_{BC})\), multisets | EXPLORED, `scripts/z2_note48/matchings.log`, on Paley(9), \(\Gamma'\), \(\Gamma_3\), \(\Gamma_4\), BvLS |
| \(W\) bijects with the non-edges of each part of the link; \(r_{AB} + N_{AB} = (k-2)/2\) | hand proof, §4 |
| three pairwise disjoint perfect matchings when \(\delta = 0\), assuming §3 | conditional rewriting; does not forbid \(\delta = 0\) |
| per-\(w\) profile on the eleven rows of §3, except Paley(9) | EXPLORED, note 49; does not force \(\delta \ge 1\) |
| Lean module | none |
