# Path 49. The per-w profile does not force a grid

Date: 2026-11-02. Branch `feat/hz2-cube-and-conquer`. No SAT run, no Lean file.
This note replaces the forensic summary of the same date. Status of \(\delta \ge 1\): **PENDING**. The measurement below is **EXPLORED**.

## Short answer

On one triangle from each row of note 48 §3, except Paley(9), the profile of \(w \in W\) does not force \(\delta(\Delta) \ge 1\). The two sums checked by the script are identities, so they hold for a triangle with \(\delta = 0\) as well. The integers 60761 and 9169 count ways to share tokens among seven pattern names. They are not links.

## 1. The measurement

Script: `scripts/z2_note48/w_profile.py`. Log: `scripts/z2_note48/w_profile.log`, SHA-256 `39ddc74d2ac319ae500f3d5e204722e6361c41dc7b36906cf9d78f3da09af275`. Graphs: `data/controls/{twin243,gamma3_aut864,gamma4_aut3888,bvls243}.edges`. The regression `tests/test_w_profile_permutation.py`, in the main checkout, imports that script: 6 passed in 0.18 s.

For each \(w \in W\) and each pair of parts, the script records \(|f_{XY}(e_X(w)) \cap e_Y(w)|\) and whether \(f_{XY}(e_X(w))\) is an edge of \(\tau_Y\). Here \(e_X(w) = N(w) \cap X_X\). The result of a triangle is the multiset of the three pairs.

The sample is the eleven rows below. Paley(9) has \(k = 4\) and \(W = \emptyset\), so it has no profile. \(4 \times 891 = 3564\) is the number of triangles in the four controls of degree 22. The script does not walk them. It checks these eleven, and the six permutations of each, 66 calls. `build_triangle_context` sorts the three vertex ids before computing, so those six calls rebuild one context. The pass cannot fail.

| row | graph | \(\delta\) | \(\{r_{AB},r_{AC},r_{BC}\}\) | triangle | \(\mathrm{fix}(\mu)\) |
|---|---|---|---|---|---|
| 1 | \(\Gamma'\) | 1 | \(\{1,1,1\}\) | (12, 134, 217) | 2 |
| 2 | \(\Gamma'\) | 2 | \(\{2,2,2\}\) | (3, 12, 21) | 4 |
| 3 | \(\Gamma'\) | 10 | \(\{10,10,10\}\) | (0, 1, 2) | 20 |
| 4 | \(\Gamma_3\) | 2 | \(\{2,2,10\}\) | (3, 51, 63) | 4 |
| 5 | \(\Gamma_3\) | 2 | \(\{2,6,6\}\) | (0, 5, 7) | 4 |
| 6 | \(\Gamma_3\) | 4 | \(\{4,4,4\}\) | (0, 9, 18) | 8 |
| 7 | \(\Gamma_3\) | 10 | \(\{10,10,10\}\) | (0, 1, 2) | 20 |
| 8 | \(\Gamma_4\) | 4 | \(\{4,4,4\}\) | (0, 29, 55) | 14 |
| 9 | \(\Gamma_4\) | 6 | \(\{6,6,10\}\) | (0, 3, 6) | 12 |
| 10 | \(\Gamma_4\) | 10 | \(\{10,10,10\}\) | (0, 1, 2) | 20 |
| 11 | BvLS | 10 | \(\{10,10,10\}\) | (0, 1, 2) | 20 |

Row 8 is the known excess on \(\Gamma_4\): \(\delta = 4\) and \(\mathrm{fix}(\mu) = 14\). On these eleven triangles the intersection size is 0 or 1, and the state (intersection 1, and the image is a \(\tau\)-edge) does not occur. That is a property of the sample.

## 2. The two sums

Both sums hold on the 33 pairs in the log. They are not special to \(\delta \ge 1\).

The indicator sum is note 48 §4. The non-edges of \(X_A\) are in bijection with \(W\), and \(N_{AB}\) of them are sent by \(f_{AB}\) onto edges of \(\tau_B\). Therefore

\[
\sum_{w \in W} \mathbf{1}_\tau(w) = N_{AB} = \frac{k-2}{2} - r_{AB}.
\]

The intersection sum is the same counting with \(\lambda = 1\). The edge \(p\,f_{AB}(p)\), for \(p \in X_A\), has one common neighbour. It lies in \(X_C\) exactly when \(p\) is a fixed point of the monodromy, and otherwise it is a single vertex of \(W\). Counting pairs \((w,p)\) gives

\[
\sum_{w \in W} i_{AB}(w) = (k-2) - \mathrm{fix}(\mu).
\]

Both identities keep a non-negative value at \(r = 0\) and \(\mathrm{fix}(\mu) = 0\). The synthetic routine does not test them: it inserts these marginals as input. Hand proof for the two identities; the eleven-row check is **EXPLORED**.

## 3. The integers 60761 and 9169

`evaluate_synthetic_disjoint_link` does not build three matchings and does not build \(W\). It counts non-negative integer solutions of a token equation. Each pair is given the marginals of §2 at \(r = 0\) and \(\mathrm{fix}(\mu) = 0\): \((k-2)/2\) tokens of type T, \(k-2\) tokens of type 1, and the rest type 0. Intersection 2 and the state (1, True) are set to zero. The tokens of the three pairs are then packed into the seven names seen on the eleven triangles: `000`, `001`, `00T`, `011`, `01T`, `0TT`, `111`.

That equation has 60761 solutions at \(k = 22\) and 9169 at \(k = 14\). The same two numbers were recomputed from the equation alone. A solution is a 7-tuple of multiplicities. The case \(b(\Delta) > 0\), hence \(\mathrm{fix}(\mu) = b(\Delta) > 0\) while \(\delta = 0\), is not in the count.

## 4. The slack expression

For one pair,

\[
\sum_{w \in W}\bigl(2 - i_{XY}(w) - 2\mathbf{1}_\tau(w)\bigr) = (k-2)(k-6) + \mathrm{fix}(\mu) + 2r_{XY}.
\]

On row 1 this is \(20 \cdot 16 + 2 + 2 = 324\). At \(k = 22\), \(r = 0\), \(\mathrm{fix}(\mu) = 0\), it is 320. The quantities \((k-2)(k-13)/2\), namely 90 at \(k = 22\) and 6 at \(k = 14\), are a different number: \(|W|\) minus the total number of T-tokens and 1-tokens across the three pairs, at \(r = 0\) and \(\mathrm{fix}(\mu) = 0\). It is positive for \(k > 13\), which says those tokens fit in \(W\).

## 5. What the run decides

The alphabet of the eleven triangles, together with the two identities, does not force \(\delta \ge 1\). A matching token count is not a subgraph of a strongly regular graph, and a failure of one synthetic draw would not be a proof. This agrees with note 48 §2 and §4. It retires this profile. It does not select the next argument.

hZ2, no isolated line, and \(\delta \ge 1\) stay **PENDING**. There is no new Lean file.

## 6. The 29 K-types, as note 31 states them

Note 31 records r08–r28 as **PROVED** at CNF scope, CaDiCaL `s UNSATISFIABLE` and drat-trim `s VERIFIED` with exit 0, including the reruns r10 (3,226,693 conflicts; wall 3,077 s; check 6,954 s; core 345,342) and r12 (1,122,939 conflicts; wall 1,505 s; check 1,586 s; core 314,372). The local proof files were deleted after the note says they were uploaded. `drat-trim` was not run again for this note.

The eight open types, from the same table, are r00 \(\emptyset\), r01 \(P_2\), r02 \(P_3\), r03 \(2P_2\), r04 \(C_3\), r05 \(P_4\), r06 \(P_2+P_3\), r07 \(3P_2\). Each reached the 3 h cap with no verdict (**EXPLORED**). hZ2 still needs their refutations.
