# Path 12. Theorem P in Lean

Date: 2026-10-22. Status of hZ2: **PENDING**.

Scope: a Lean 4 formalization of Theorem P, Steps 1 to 7 of 11_sparse_cubes.md §1. The formalization wrote Conway/Z2NoTwinEdge.lean, Conway/TestZ2NoTwinEdge.lean and this note. It ran no SAT solver, did not log in to omarchy, did not touch the CaDiCaL and drat-trim processes that were running on the Mac, and did not read or write the portable disk.

## Short answer

1. Theorem P is PROVED (choice-free) in Lean. `Matrix99.Z2NoTwinEdge.noTwinEdge` states that no flip84-invariant Conway residual has a matching edge whose six edge-pairs are all of kind 2. Its axioms are [propext, Quot.sound]. The two files contain no `sorry`, no `axiom` declaration and no `native_decide`.
2. For edge 0 there are two forms. `noTwinEdge0` uses the quotient condition K2 on the six edge-pairs through edge 0. `noTwin0` uses the vertex condition {0, u} ~ {0, u'} and {0, u} ~ {1, u}. `twin0_iff_K2` proves that the two conditions agree for a flip84-invariant residual, which is Step 1 of 09_twin_edges.md for edge 0.
3. `noInvolution_iff_q0` proves that hZ2 holds iff no flip84-invariant Conway residual has all seven edges non-twin. That is case q0 of 10_twin_count.md. This is a reduction. hZ2 stays PENDING.
4. `noTwin'` and `noTwoTwin'` re-derive `Z2NoTwin.noTwin` and `Z2TwoTwin.noTwoTwin` from Theorem P.
5. Theorem P refutes no CNF. The even-quotient cube CNFs `kc_*.cnf` are not affected, and the 20 open q0 cubes stay open.

## Statement

```lean
-- Conway/Z2Cases.lean and Conway/Z2TwoTwin.lean
def FlipConway (X : Matrix 84 84) : Prop :=
  ConwayAdj (block_A X) ∧ ∀ y z, X (flip84 y) (flip84 z) = X y z
def K2 (X : Matrix 84 84) (c : Fin 21) : Prop := Q X (lo c) (hi c) = 2

-- Conway/Z2NoTwinEdge.lean
theorem noTwinEdge :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7), FlipConway X ∧ ∀ c : Fin 21, inB i c = true → K2 X c
```

The test file decodes the hypothesis for edge 0 (`through0`, `k2_decode`). The edge-pairs through edge 0 are c = 0, ..., 5. With s = e2 c, the condition K2 X c reads X {0, 2s} {0, 2s+1} + X {0, 2s} {1, 2s} = 2. The control `hyp_satisfiable` in the same file shows that the all-ones matrix satisfies the hypothesis. So the contradiction needs `FlipConway`, not the hypothesis alone.

## From the hand proof to Lean

The notation is that of 11_sparse_cubes.md. The points of edge 0 are p = 0 and p' = 1. W is the set of the 60 far vertices that avoid edge 0, the indices 24 to 83 of `nePairs`. T is the triangle of edges {1, 2, 3}, with the points 2 to 7. k(v) = |base Φ(v) ∩ T| is `kk X v`, the number of z in 2..7 with {0, z} ~ v.

| hand proof | Lean | inputs |
|---|---|---|
| edge 0 twin, vertex form | `twin0_of_K2`, `K2_of_twin0`, `twin0_iff_K2` | kernel tables `k2_data`, `k2rep_data` |
| star facts at p and p' | `nb0`, `nb1`. The only far neighbours of {0, x} through 0 and 1 are {0, x'} and {1, x} | `Z2Quotient.incidence` (fact 3.2) |
| Step 1 | `kk_le` (k(v) ≤ 2, from \|Φ(v)\| = 2), `kk_flip` (k(tv) counts Ψ(v) ∩ T) | fact 3.2, flip invariance |
| Step 2 | `c2`, the common neighbours in W of {0, x1} and {0, x2} | `Z2Quotient.sq_eq` (λ = 1, μ = 2), `nb0`, `nb1` |
| Step 3 | `c3`, the neighbours in W of {0, x} through a point a | fact 3.2, `nb0`, `nb1` |
| Step 4 (k = 14) | `sB_val`, `step4`. k(v) + k(tv) + e_T(v) = 3 for v in W | `Z2TwoTwin.sB_oneG`, `Z2TwoTwin.sB_zero_K2` |
| Step 5 | `kk`, `mm`, `eT`, `ne3`, `gv`, `fo` | definitions |
| Step 6 | `sum_pairs` (12), `sum_km` (24), `sum27` (27), `fo_sum` (S = 63) | `c2`, `c3`, kernel tables |
| Step 7 | `fo_even` | `kk_le`, `step4`, kernel table `par_data` |
| contradiction | `no_twin_edge0`, `noTwinEdge0`, `noTwin0` | |
| every edge | `noTwinEdge` | `swapE`, `edge_data`, `K2_relabel`, `Z2Block.relabel` |

## Differences from the hand proof

The Lean proof uses Steps 1 to 4 only through the counts that Steps 6 and 7 need. It does not build Φ as a function.

- Step 2 enters as the count `c2`. For j1 = {0, x1} and j2 = {0, x2}, the number of common neighbours in W is kEntry(j1, j2) - 2 [j1 = j2] - [j2 = {0, x1'}]. This is 1 for a non-twin pair, 0 for a twin pair and 10 for j1 = j2. For v in W, k(v) ≤ 2 gives k(v)² = k(v) + 2 [k(v) = 2]. Over W, Σ k² = 6 · 10 + 24 · 1 + 6 · 0 = 84 (`sum_kk2`) and Σ k = 60 (`sum_kk`). So Σ [k(v) = 2] = 12 (`sum_pairs`). The value 0 on twin pairs is the fact that Φ(v) is never a twin pair.
- Step 3 enters as the count `c3`. For j = {0, x} and an even point a of T, the count is 2 when a and x lie in different edges and 0 when a is x or x'. The value 0 is the disjointness of base(v) and base Φ(v) that the review in 11_sparse_cubes.md adds to Step 6. In Lean it follows from fact 3.2 and the star facts, not from Step 4.
- Step 4 enters only as k(v) + k(tv) + e_T(v) = 3 for v in W, together with k(v) ≤ 2 and k(tv) ≤ 2. The 1-factor statement on all of Y is not formalized, because Step 7 does not need it.
- `Z2TwoTwin.sB_oneG`, the k = 14 saturation step, is used only in `sB_val`, and only `step4` uses `sB_val`. This agrees with the remark in 11_sparse_cubes.md that Step 4 is the only place where k = 14 enters.
- Step 7 is the kernel table `par_data`. For each of the 60 vertices v of W and each pair a, b ≤ 2 with a + b + e_T(v) = 3, it checks that [o ∉ E3] + [a = 2] + a m(v) + [b = 2] + b m(tv) is even. It replaces the case analysis of the hand proof.
- The hand proof treats edge 0 and cites the 2^7 ⋊ S7 relabelling for the other edges. Lean uses `swapE i`, the point permutation that exchanges edges 0 and i. The kernel table `edge_data` checks that `swapE i` sends the two orbits over each edge-pair through edge 0 to mate orbits over an edge-pair through edge i.
- 11_sparse_cubes.md suggested a file Conway/Z2OneTwin.lean with a theorem `noOneTwin`. This task named the file Conway/Z2NoTwinEdge.lean. `noTwinEdge0` has the statement suggested for `noOneTwin`.

## Kernel tables

The module has 20 checks by `decide +kernel`. They compute with `pin a y = ind a (nePair y)`, `kEntry`, `twinPair`, `flip84` and the orbit tables of Conway/Z2Quotient.lean. None of them evaluates `B_val` or `K_val`. Those appear only through the rewriting lemmas `B_val_eq` and `K_val_eq` inside proofs.

| table | content |
|---|---|
| `part_data` | every far vertex contains 0, contains 1 or lies in W, and only one of these holds |
| `tw_data`, `k2_data`, `k2rep_data` | for j = {0, x}, the far vertices {0, x'} and {1, x}, and the representatives over the edge-pairs through edge 0 |
| `w3_data` | the vertices {0, z} and {1, z}, z in 2..7, are the 12 vertices over the edge-pairs {0, 1}, {0, 2}, {0, 3} |
| `par_data` | Step 7, as above |
| `sum27`, `sum84_data`, `sum60_data`, `d10_data`, `sum8_data`, `sub_data` | the closed sums 27, 84, 60, 10 and 8 used in Step 6 |
| `edge_data`, `swap_invol`, `swap_tw` | the relabelling from edge i to edge 0 |

Before I wrote the Lean file, a separate Python script recomputed every table. It found no odd orbit term and the sums 27, 84, 60, 10 and 8. The script is in the session scratchpad and is temporary, so its status is EXPLORED. The kernel checks are the record.

## Verification

Lean 4.33.1, worktree .worktrees/hz2-cubes at HEAD 05fd4fb with untracked files. The checks of the new files ran under a limit of 300 s and 2 GiB of physical footprint, measured with `proc_pid_rusage` as in scratch/lead_bounded_long_20261011.py. The largest footprint I measured was 700 MiB.

```bash
lake build --no-build Conway.Z2TwoTwin   # All targets up-to-date (37 jobs)
lake build Conway.Z2NoTwinEdge           # Built Conway.Z2NoTwinEdge (9.1s)
lake build Conway.TestZ2NoTwinEdge       # Built Conway.TestZ2NoTwinEdge (2.8s)
lake env lean Conway/Z2NoTwinEdge.lean
lake env lean Conway/TestZ2NoTwinEdge.lean
```

Lake replayed the dependencies and compiled only the two new modules. Each theorem has a `#print axioms` line at the end of its file, and its docstring records the printed set. A script compared the two for every theorem and found no mismatch.

| file | theorems | [propext, Quot.sound] | [propext] | no axioms |
|---|---|---|---|---|
| Conway/Z2NoTwinEdge.lean | 64 | 53 | 5 | 6 |
| Conway/TestZ2NoTwinEdge.lean | 14 | 9 | 4 | 1 |

No theorem depends on `Classical.choice` or `sorryAx`.

After the merge with `feat/aut-trivial-reduction` (e564d76, 2026-10-23), the statement of `noInvolution_iff_q0` and its pin in the test use `Function.CBijective`, because the refactor bf13c1c renamed `Function.Bijective`. On top of a build of that branch, `lake build Conway.Z2NoTwinEdge` (15 s, 681 MiB) and `lake build Conway.TestZ2NoTwinEdge` (3.7 s) exit 0, and the axiom sets above are unchanged. The local build of the root module stopped at `Conway.Z84Symmetry`, which the merge does not change and which needs more than 3 GiB. The Lean Action CI of the pull request builds the full library.

## Status and open points

- Theorem P is PROVED (choice-free) for flip84-invariant Conway residuals, for every edge.
- Case q0 is PENDING. `noInvolution_iff_q0` reduces hZ2 to it, and nothing here excludes any part of it.
- No CNF is refuted. In particular `kc_0854.cnf`, which encodes the even quotient, is not refuted. Theorem P uses which vertex of an orbit is adjacent, and the even quotient does not record that (11_sparse_cubes.md §4.2).
- The root module Conway.lean imports Conway.Z2NoTwinEdge and Conway.TestZ2NoTwinEdge. Conway/Z2TwoTwin.lean, which the module imports, is committed with it.
- 10_twin_count.md and 11_sparse_cubes.md were written before the formalization and call Theorem P hand-derived. Both now carry an update note that points here.
