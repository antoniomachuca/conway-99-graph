# Path 13. Lean interface for a q0 parity argument

Date: 2026-10-23. Status of hZ2: **PENDING**. Status of q0: **PENDING**.

This note maps citations. It is not a proof that q0 is empty, and it does not assert that a parity obstruction exists. No Lean file was added. `docs/hz2_paths/13_q0_parity.md` and `docs/hz2_paths/13_q0_parity_audit.md` are absent, so there is no hand argument to formalize. This note did not run `lake` or `lean`. Axiom lines below are the ones already written in the module docstrings and in `docs/hz2_paths/12_theoremP_lean.md`. They were not reprinted by a build in this session.

## The statement still open

`Matrix99.Z2NoTwinEdge.noInvolution_iff_q0` equates the body of hZ2 with the emptiness of q0. The q0 side is

```lean
¬ ∃ X : Matrix 84 84, FlipConway X ∧
    ∀ i : Fin 7, ¬ ∀ c : Fin 21, inB i c = true → K2 X c
```

`FlipConway` is `ConwayAdj (block_A X)` together with flip84 invariance of `X`. `K2 X c` is `Q X (lo c) (hi c) = 2`. An edge is quotient-twin when all six of its edge-pairs satisfy `K2`. The formula says that no flip84-invariant Conway residual has every matching edge failing that test.

A later proof would discharge that negation and then apply the right-to-left direction of `noInvolution_iff_q0`. The negation is not a theorem. hZ2 stays **PENDING**.

## What a q0 proof can cite

Each row names the lemma, the hypothesis a caller must already have, and the role it can play while every edge fails to be quotient-twin. "Recorded" means the docstring states a choice-free kernel proof with the axiom set shown. This session did not recompile them.

| lemma | hypothesis beyond the data | role under q0 |
|---|---|---|
| `Z2Quotient.incidence` | `ConwayAdj (block_A X)` | For a point `b` and a far vertex `y`, the number of neighbours of `y` through `b`, plus `[b ∈ y]`, plus `[b' ∈ y]`, equals 2. No twin edge is used. `Z2NoTwinEdge.inc` is the same count with `pin`. |
| `Z2Quotient.sq_eq` | `ConwayAdj (block_A X)` | The vertex form of λ = 1 and μ = 2. `sumFin (fun k => X y k * X k z) + X y z = K_val y z`. |
| `Z2Quotient.row12`, `Q_row` | `ConwayAdj (block_A X)` | Each far vertex has 12 far neighbours. `Q_row` is the orbit sum. |
| `Z2Quotient.quotient_U` | `ConwayAdj` and flip84 invariance | Orbit equation (U). |
| `Z2Quotient.quotient_Ue` | `ConwayAdj (block_A X)` only | For each matching edge `v` and each orbit `o`, the `Q`-mass of `o` on orbits through `v` is `4 - 2 [v ∈ e(o)]`. This is the mass-4 count. It does not split the mass into a 1-factor. |
| `Z2NoTwin.Ue_base` | `FlipConway` | The same mass, grouped by edge-pair. `sumFin (fun c => ib v c * sB X o c) + 2 * ib v (bs o) = 4`. |
| `Z2Quotient.Q_sq_row` | `FlipConway` | Diagonal of (U). The sum of squares of a `Q` row is 14. This is a k = 14 input that does not need a twin edge. It does not force an entry 2. |
| `Z2Block.X_self_flip` | `ConwayAdj` and flip84 invariance | `X y (flip84 y) = 0`. Recorded as choice-free in `Conway/Z2Partner.lean` and in `AGENTS.md`. The printed axiom line was not rechecked here. |
| `Z2Block.partner` | same | The common neighbours of `y` and `flip84 y` are one flip84 orbit. Same recording as `X_self_flip`. |
| `Z2NoTwinEdge.kk_le` | `FlipConway`, and `v` in `W` | `kk X v ≤ 2`. The proof uses `inc` at the point 0 and `part_data`. It does not use `Twin0`. |
| `Z2NoTwinEdge.kk_flip` | `FlipConway` | `kk X (flip84 v)` counts the neighbours of `v` in the flipped triangle vertices. |
| `Z2NoTwinEdge.Q_orb`, `Q_pair`, `sB_orb` | `FlipConway` | Bookkeeping between a vertex entry of `X` and `Q` or `sB`. |
| `Z2NoTwinEdge.noTwinEdge` | none | If some matching edge has all six edge-pairs of kind 2, the residual is impossible. A q0 argument cites this to close that branch. The lemma says nothing about a residual in which every edge fails the test. |
| `Z2NoTwinEdge.noInvolution_iff_q0` | none | The bridge from emptiness of q0 to hZ2. Its proof already calls `noTwinEdge` on any residual that has a quotient-twin edge. |

`kk` itself sees which vertex of an orbit is adjacent. `Q` and `quotient_Ue` add the two vertices of an orbit. A count that uses only those orbit sums does not see Φ. The brief in `13_q0_parity_brief.md` asks for a system that does.

### incidence

`incidence` is the vertex-level count the brief names. For `j = {0, x}`, so `pin 0 j = 1` and `pin 1 j = 0`, it gives exactly one far neighbour of `j` through the point 0, and exactly one through the point 1. It does not name those neighbours. Naming them as `{0, x'}` and `{1, x}` is `nb0` and `nb1`, and both take `Twin0`.

`quotient_Ue` is the sum of `incidence` on the two points of an edge, aggregated to orbits. The docstring of `quotient_Ue` records axioms `[propext, Quot.sound]`. Under q0 the right-hand side is still 4 on an edge outside `e(o)`. The sum may split across edge-pairs of kind 0, 1, and 2. No lemma forces each disjoint pair to contribute 1.

### Star maps

`μ_p`, `β_p`, and `ν̃_p` are not defined in `Conway/*.lean`. The hand account is `docs/hZ2_twin.md` §2. The control script named there is **EXPLORED**. Nothing in that section is a kernel lemma.

The pieces a definition would call are already in the table above. `incidence` and `sq_eq` give the unique third vertex of the triangle `p ~ {p, u}` and the second common neighbour of `p'` and `{p, u}`. `X_le_one`, `X_symm`, and `X y y = 0` give that the resulting map on the 12 points is a fixed-point-free involution once it is defined. `X_self_flip` is the input the hand note uses to show `ν̃_p` has no fixed point. `partner` is the orbit form of the same common-neighbour count. Flip84 invariance is the input the hand note uses to show `ν̃_p` is an involution.

`nb0` and `nb1` are the star facts after `μ` and `ν̃` have both been set equal to the twin map `t`. Their hypothesis is `Twin0 X`, which is `∀ j, pin 0 j = 1 → PairAt X j (twinPair j)`, with `PairAt X u v` equal to `X u v = 1 ∧ X u (flip84 v) = 1`. `twin0_iff_K2` records that, for a flip84-invariant residual, this is the same statement as "every edge-pair through edge 0 is kind 2". Both directions are in `Conway/Z2NoTwinEdge.lean`. The docstring records axioms `[propext, Quot.sound]`.

q0 at edge 0 is the negation of that statement. `twin0_iff_K2` rewrites it as `¬ Twin0 X`. `Twin0` quantifies over every far vertex through 0. A lemma that extracts a witness `j` with `pin 0 j = 1` and `¬ PairAt X j (twinPair j)` is not in the file. The domain is `Fin 84` and `PairAt` is decidable, so the witness is a finite search, and that search is one of the new lemmas below. `nb0` and `nb1` apply only when `Twin0` holds.

The equivalence is written for edge 0 only. `swapE`, `edge_data`, and `K2_relabel` transport a quotient-twin edge `i` to a quotient-twin edge 0. The opposite transport, "edge `i` fails to be quotient-twin if and only if edge 0 fails in the relabelled residual", is not a lemma.

### `sB_oneG`

```lean
theorem sB_oneG (hC : FlipConway X) {o : Fin 42} {c : Fin 21}
    (hall : ∀ c', inB (e1 c) c' = true → K2 X c') (hd : meetB c (bs o) = false) :
    sB X o c = 1
```

`e1 c` is one of the two matching edges of the edge-pair `c`. `hall` says that edge is quotient-twin. The docstring records axioms `[propext, Quot.sound]`. The header of `Conway/Z2TwoTwin.lean` calls the surrounding lemmas twin-free in the sense that they do not assume every matching edge is twin. `hall` is still a twin edge, the edge `e1 c`.

q0 says that for every `i : Fin 7` the corresponding `hall` is false. `sB_oneG` therefore has no call site under q0. The same holds for `sB_val` and `step4`, which pass `hall` for edge 0 and conclude `kk X v + kk X (flip84 v) + eT v = 3` for `v` in `W`. That identity is the only place Theorem P uses k = 14. Both lemmas take the edge-0 twin hypothesis that `noTwinEdge` already excludes.

The identity that remains is `Ue_base`. Its right-hand side is 4. It does not conclude `sB X o c = 1`.

### `sB_zero_K2`

```lean
theorem sB_zero_K2 (hC : FlipConway X) {o : Fin 42} {c : Fin 21} (hk : K2 X c)
    (hc : c ≠ bs o) (hmt : meetB (bs o) c = true) : sB X o c = 0
```

The extra hypothesis is kind 2 on the single edge-pair `c`, plus that `c` meets `e(o)` and is not `e(o)`. The docstring records axioms `[propext, Quot.sound]`. A branch in which that one pair is kind 2 may cite it. q0 still allows some pairs to be kind 2, because an edge fails to be quotient-twin as soon as one of its six pairs fails.

A uniform count on `W` cannot cite it. Citing it for every edge-pair through one edge is the hypothesis of `sB_val`, which is the twin edge.

`sB_le1g` and `sB_meetg` have the same shape. Each takes `K2`, or `Q = 2` on a mate, at the pair it mentions. They are not available as identities of a residual in which those pairs are not kind 2.

### `noTwinEdge`

```lean
theorem noTwinEdge :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7), FlipConway X ∧ ∀ c : Fin 21, inB i c = true → K2 X c
```

The docstring records axioms `[propext, Quot.sound]`. `12_theoremP_lean.md` records the build of `Conway.Z2NoTwinEdge` on 2026-10-22. The theorem excludes a residual that has at least one quotient-twin matching edge. In the proof of `noInvolution_iff_q0` it is used once, on that branch.

It is not an input to a counting argument about residuals with no quotient-twin edge. Assuming `K2` on all six pairs of some edge inside such a count contradicts `noTwinEdge` and ends that branch. It does not constrain the branch the count was written for.

### `noInvolution_iff_q0`

The statement is the biconditional quoted above. The docstring records axioms `[propext, Quot.sound]`. One direction deletes a residual with a quotient-twin edge by `noTwinEdge`, then invokes `noInvolution_iff_noFlipResidual`. The other direction forgets the side condition that every edge fails to be quotient-twin.

The lemma is the last citation of a q0 nonexistence proof. It does not contain one.

## Lemmas that stay inside Theorem P

These are proved under `Twin0` or under `∀ c, inB 0 c = true → K2 X c`. A q0 file that assumed either hypothesis would be proving a case `noTwinEdge` already closes. The docstrings record axioms `[propext, Quot.sound]` for each.

| lemma | why it does not apply to q0 |
|---|---|
| `nb0`, `nb1`, `sum_nb0`, `sum_nb1` | The unique neighbour through 0 or 1 is the twin vertex. Hypothesis `Twin0`. |
| `c2`, `c3`, `wnb10` | Built by subtracting those twin neighbours from `sq_eq` and `incidence`. |
| `sum_kk`, `sum_kk2`, `sum_kma`, `sum_km`, `sum_pairs` | The Step 6 totals. Each takes `Twin0`, through `c2` and `c3`. |
| `sB_val`, `step4` | `sB_oneG` and `sB_zero_K2` on all six pairs through edge 0. |
| `fo_even`, `fo_sum`, `no_twin_edge0` | `fo_even` calls `step4`, then the kernel table `par_data`. |
| `noTwinEdge0`, `noTwin0` | Edge 0 of Theorem P. Corollaries of `no_twin_edge0`. |

`par_data` itself has no graph hypothesis. It checks that for `v` in `W` and for `a, b ≤ 2` with `a + b + eT v = 3`, the orbit term is even. The equality `a + b + eT v = 3` is `step4`. `kk_le` still bounds each of `k(v)` and `k(tv)` by 2 with no twin hypothesis. Without `step4` the pair is not restricted to that diagonal, so `par_data` does not evaluate the terms a q0 count would have to consider.

`sum27`, `part_data`, `w_data`, `w3_data`, `tw_data`, and the other `decide +kernel` tables in the module are properties of the fixed indexing. A later proof may cite them. They do not mention `X`.

## Lemmas that would be new

None of the following is in the development. Each stays **PENDING** until a hand argument exists and a later session compiles it. This note does not supply the argument.

1. Transport of a failed twin edge along `swapE`. The statement is that edge `i` fails to be quotient-twin if and only if edge 0 fails to be quotient-twin in `pullX X (rhoP (swapE i))`. The ingredients are `swap_invol`, `edge_data`, `K2_relabel`, `relabel`, and `twin0_iff_K2`. This is bookkeeping. It is not a parity count.

2. The star maps as functions on the 12 points opposite a point `p`, and a witness that an edge fails to be twin. The statements to match are those in `docs/hZ2_twin.md` §2. `μ_p` is a fixed-point-free involution. `ν̃_p = t ∘ β_p` is a fixed-point-free involution. Edge `{a, p}` is twin exactly when both maps equal `t` at every point of the opposite 12. The edge-0 case of the last sentence, for all twelve points at once, is `twin0_iff_K2`. The maps themselves are not formalized. Neither is the finite search that turns `¬ Twin0 X` into one far vertex `j` through 0 with `¬ PairAt X j (twinPair j)`.

3. Replacements for `c2` and `c3` whose subtracted neighbours are the `μ` neighbour and the `ν̃` neighbour. The right-hand side then depends on whether that neighbour is the twin vertex. Under q0 the edge contributes at least one point where it is not. A uniform sum has to carry that point. No such lemma exists.

4. A k = 14 identity with no quotient-twin edge among its hypotheses. The identities already available are `Q_sq_row` (sum of squares 14), `Q_row` (sum 12), and `Ue_base` (mass 4). None of them is `step4`. `13_q0_parity.md` is absent, so this note names no further identity.

5. Counting lemmas in the shape of `fo_sum` and `fo_even`, with hypothesis the q0 formula above, whose two evaluations of one sum disagree in parity. `par_data` does not serve as the finite check, for the reason in the previous section. The support, the even coefficients, and the odd right-hand side would be part of the hand argument. They are not in this note.

6. The closing lemma, the negation displayed in the first section. Composed with `noInvolution_iff_q0` it would be the body of hZ2. It is not stated as a theorem. q0 is not shown to be empty.

## File boundary

`Conway/Z2Q0Parity.lean` was not created. The brief allows that file only when `13_q0_parity.md` contains a complete hand argument and `13_q0_parity_audit.md` does not reject it, and only while no `lake` process is running. The two notes are absent. A `lake build Conway.Z2TwoTwin` chain was already running in this worktree, and this session did not start `lake` or `lean`.

A later file, if those conditions hold, imports `Conway.Z2NoTwinEdge` and obtains `incidence`, `Ue_base`, `kk_le`, `noTwinEdge`, and `noInvolution_iff_q0` by that import. It does not assume `Twin0` or `K2` on all six pairs of an edge. It does not call `sB_oneG`, `sB_val`, `step4`, `nb0`, `c2`, `c3`, or `fo_even` on a residual that satisfies the q0 side condition. No `sorry`.
