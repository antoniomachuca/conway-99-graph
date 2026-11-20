# Path 46. The lower bound \(|K| \ge 4\)

Date: 2026-11-01. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).
No SAT solver, no DRAT, no ssh. One integer matrix identity was rechecked in Python.
No Lean module: the identities below hold for every value of \(|K|\), so there was nothing to formalize.

Status of hZ2: **PENDING**. Status of \(|K| \ge 4\): **PENDING**.

## Short answer

The bound does not follow from the quotient equations, from the spectrum of \(Q\), or from Burnside on the subgraph families whose cardinalities are fixed by \(\lambda = 1\) and \(\mu = 2\).

1. The mate-difference vector of a base with mate entry \(q \in \{0,1,2\}\) has a positive squared length on the eigenvalue-3 space of \(Q\), namely \((8-2q)/7\). All three row kinds are allowed by this length.
2. The trace of the eigenvalue-3 projector against the mate swap is an affine function of \(s = \kappa_1 + 2|K|\). Expanding the same trace from \(Q^2 + Q = 12I + 4J - M_q\) returns the same affine function. The two sides agree for every integer \(s\).
3. On the controls, \(Q\) does not commute with the mate swap (1,692 mismatches on one \(\Gamma_3\) quotient, 1,404 on one \(\Gamma_4\) quotient). A proof cannot assume that symmetry.

Local counting remains silent, as in notes 36–40. The global counts that are actually determined (edges, triangles, induced \(C_4\), induced \(C_5\)) have \(t\)-fixed sides independent of \(|K|\), as in note 41. What is left is an inequality that uses the \(k = 14\) saturation in the sparse direction. The existing saturation arguments (`noTwin`, `noTwoTwin`, Theorem P, Theorem P′) cut configurations with many kind-2 pairs.

## 1. Spectrum of \(M_q\) and of \(Q\)

Orbits are the 42 pairs \((b, s)\) with \(b\) a 2-subset of the seven lines and \(s \in \{0,1\}\). \(M_q(o,w) = |e(o) \cap e(w)|\).

Direct integer arithmetic gives the matrix identity

\[
M_q(M_q - 10I) = 8J.
\]

(The same identity is recorded in note 05; it was recomputed here, 0 failures on the \(42 \times 42\) product.) The trace is \(\operatorname{tr} M_q = 84\), and every row sums to 24, so \(M_q\mathbf{1} = 24\mathbf{1}\). On a vector orthogonal to \(\mathbf{1}\) the identity forces the eigenvalue to be \(10\) or \(0\). The trace then gives multiplicities \(24^1\), \(10^6\), \(0^{35}\). This deduction is a hand proof from the identity. The identity itself is a finite check (**EXPLORED**).

Equation \((U)\) is \(Q^2 + Q = R\) with \(R = 12I + 4J - M_q\). The eigenvalues of \(R\) on the three spaces are \(156\), \(2\) and \(12\), all distinct. A symmetric \(Q\) commutes with \(R\), so it preserves the three spaces. The scalar equation \(\lambda^2 + \lambda = R\)'s eigenvalue forces

- \(\lambda = 12\) on the 24-line,
- \(\lambda \in \{1,-2\}\) on the 10-space,
- \(\lambda \in \{3,-4\}\) on the kernel.

\((Ue)\) is the statement that \(Q\) acts as \(-2\) on the whole 10-space: the vectors \(h_i(o) = 5\) if line \(i\) meets \(o\) and \(-2\) otherwise span that space, and \(Qh_i = -2h_i\) is the edge-mass rule. With trace \(0\) and dimensions \(1+6+35\), the multiplicities on the kernel are then the unique solution of \(3a + 7b = 140\) in range, namely \(a = 0\) ones of eigenvalue \(1\) on the 10-space and \(b = 20\) ones of eigenvalue \(3\). So

\[
Q:\quad 12^1,\; (-2)^6,\; 3^{20},\; (-4)^{15}.
\]

This is the hand split of note 05, re-derived. It does not depend on which bases are kind 2.

## 2. Length of a mate difference

Let \(q = Q(o,\mathrm{mate}\, o) \in \{0,1,2\}\) and \(\mathrm{alt} = e_o - e_{\mathrm{mate}}\). Then \(M_q\,\mathrm{alt} = 0\), \(\|\mathrm{alt}\|^2 = 2\), and

\[
\langle Q\,\mathrm{alt},\,\mathrm{alt}\rangle = -2q.
\]

Split \(\mathrm{alt} = a + b\) into the \(3\)-space and the \(-4\)-space. The two inner products become \(3A - 4B = -2q\) and \(A + B = 2\), so

\[
A = \frac{8-2q}{7},\qquad B = \frac{6+2q}{7}.
\]

| \(q\) | kind of the base | \(A\) | \(B\) |
|---|---|---|---|
| 2 | kind 2, one edge of \(K\) | \(4/7\) | \(10/7\) |
| 1 | one direction on | \(6/7\) | \(8/7\) |
| 0 | neither direction | \(8/7\) | \(6/7\) |

Both lengths are positive for every admissible \(q\). The integer vector \(u = (Q+4I)\mathrm{alt}\) satisfies \(Qu = 3u\) and \(\|u\|^2 = 14(4-q) \in \{28,42,56\}\). No sign, denominator, or mod-4 obstruction appears.

The same computation on a single row, projecting \(e_o\) onto the kernel, gives \(\|\rho\|^2 = 10\) for each of the four row signatures of note 02 (kinds 2, 1, 0a, 0b). The row marginals forced by \((Ue)\) already meet the spectral norm.

## 3. The projector trace cancels

Let \(s = \sum q_c\), the sum of the mate entries over the 21 bases, so \(s = \kappa_1 + 2|K|\) and \(\operatorname{tr}(QM) = 2s\). Summing the lengths of §2 gives

\[
\operatorname{tr}(P_3 M) = \frac{2s}{7} - 4,
\]

where \(P_3\) is the orthogonal projector onto the eigenvalue-3 space. The Lagrange polynomial

\[
f(Q) = (Q-12I)(Q+2I)(Q+4I) = Q^3 - 6Q^2 - 64Q - 96I
\]

satisfies \(P_3 = f(Q)/(-315)\). Hence \(\operatorname{tr}(f(Q)M) = -90s + 1260\), which rearranges to

\[
\operatorname{tr}(Q^3 M) - 6\operatorname{tr}(Q^2 M) = 38s + 1260.
\]

From \(Q^2 = R - Q\) and \(QJ = 12J\),

\[
Q^3 = 13Q + 44J - QM_q - 12I + M_q.
\]

The weighted mass \(\sum_{o,w} Q(o,w)M_q(o,w)\) equals 168: the defect \(2-q\) on the two edges of each orbit contributes \(168-4s\), and the mate terms contribute \(4s\). They cancel. The resulting trace is

\[
\operatorname{tr}(Q^3 M) = 26s + 1764,
\]

and \(\operatorname{tr}(Q^2 M) = 84 - 2s\). Substitution returns \(38s + 1260\) on the nose.

The identity holds for every integer \(s\) between \(0\) and \(42\). It does not force \(s \ge 8\), nor \(s \equiv 0 \pmod 7\). On the \(k = 22\) controls the analogous compression \(\operatorname{tr}(P_4 M)\) is \(37/9\) (\(\Gamma_3\), \(|K| = 23\)) and \(23/3\) (\(\Gamma_4\), \(|K| = 31\)), which matches \(\operatorname{tr}(QM) = 4|K|\) there (no mate entry equals 1) and is not an integer. Integrality of the compression is not available as a hypothesis.

## 4. The mate swap is not a symmetry of \(Q\)

\(M\) commutes with \(M_q\), and \(M\) acts as the identity on the 24-line and on the 10-space. It does not follow that \(MQM = Q\).

One twin-type involution on each control, quotient built by `scripts/z2_nontwin_controls.py` (**EXPLORED**):

| graph | fixed vertex | mismatches of \(Q(o,w) = Q(Mo, Mw)\) | \(Q(o,\mathrm{mate})\) | \(\|K\|\) |
|---|---|---|---|---|
| \(\Gamma_3\) | 18 | 1,692 | 46 entries 2, 64 entries 0 | 23 |
| \(\Gamma_4\) | 3 | 1,404 | 62 entries 2, 48 entries 0 | 31 |

A counting argument that replaces \(Q\) by its mate-average is an extra assumption. The controls do not satisfy it.

## 5. Where a proof would have to sit

The determined \(t\)-fixed counts (note 41) and the quotient traces (§§2–3) are compatible with \(s = 0\). The frequency equations of note 02 likewise admit the constant points \(n_1 = 42\) and \(n_{0b} = 42\), both with \(|K| = 0\); those points are marginals, not matrices. Notes 36–40 show that the one-anchor and two-anchor linear and mod-2 systems are consistent on the sparse types.

The \(k = 14\) input that does cut is saturation on a kind-2 base (`sB_one`, `sB_oneG`). It is used in `noTwin` (every base kind 2), `noTwoTwin` (two fully twin lines) and Theorem P (one fully twin line). In each case the common-neighbour count is odd, and closure along kind-2 bases makes it even. With at most three kind-2 bases that pairing has too few saturated bases to run, which is why the same method does not produce \(|K| \ge 4\).

A proof of the bound has to bound a global defect (\(n_3\), the number of bare prisms, or the number \(\gamma\) of \(t\)-orbits of grids that miss \(a\)) from above, using saturation, strongly enough that

\[
|K| + 2\gamma = 231 - \frac{3b + n_3}{18}
\]

forces \(|K| \ge 4\). The right-hand side is Reimbayev's (6) together with \(n_1 = 6\cdot\#\mathrm{grids} + b\) and \(\#\mathrm{grids} = |K| + 2\gamma\) at \(k \in \{4,14\}\). Both \(b\) and \(n_3\) are free in that relation. No upper bound on them was found.

## 6. Status

| item | state |
|---|---|
| hZ2 | PENDING |
| \(\|K\| \ge 4\) | PENDING |
| \(M_q(M_q-10I) = 8J\) and the multiplicities \(24,10^6,0^{35}\) | identity EXPLORED (integer product); multiplicities hand proof from the identity and the trace |
| Spectrum of \(Q\) | hand proof from \((U)\), \((Ue)\) and that split; same numbers as note 05 |
| Mate-difference lengths \((8-2q)/7 > 0\) for \(q \in \{0,1,2\}\) | hand proof |
| Projector trace against \(M\) | hand proof that it cancels for every \(s\) |
| \(Q\) commuting with \(M\) | false on the two control quotients, EXPLORED |
| Lean module | none |
