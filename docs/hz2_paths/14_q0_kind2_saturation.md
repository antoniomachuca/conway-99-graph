# Path 14. Case q0: one kind-2 edge-pair saturates, and three at one edge are impossible

Date: 2026-10-23. Status of hZ2: **PENDING**. Status of case q0: **PENDING**.

Scope: a k = 14 obstruction inside case q0 of `Matrix99.Z2NoTwinEdge.noInvolution_iff_q0`. Hand derivation came first. The Lean modules record what is proved. Computation only searched for and checked certificates. No SAT solver ran. No ssh, no access to omarchy or `/Volumes/Untitled`, and no signal to any cadical, kissat or drat-trim process. Every Python run went through `scripts/z2_q0_parity/run_child.py` (`nice 19`, hard kill of the child's process group at 280 s). Every Lean run went through a scratchpad wrapper that measures the physical footprint with `proc_pid_rusage` and kills the process group above 2 GiB. Nothing was committed.

## Short answer

1. **S1 (k = 14).** If an edge-pair c is of kind 2, every orbit over an edge-pair disjoint from c has exactly one neighbour orbit over c. No other edge-pair needs to be of kind 2. The proof uses the row sums of the two orbits over c. They put 2 · (12 - 2) = 20 on the 2 · C(5, 2) = 20 orbits disjoint from c, and each of those orbits takes at most 1. PROVED (choice-free) as `Matrix99.Z2Q0Deg3.sB_oneK`, axioms [propext, Quot.sound].
2. **Theorem P′ (k = 14).** No flip84-invariant Conway residual has three distinct kind-2 edge-pairs through one matching edge. Equivalently, the kind-2 graph K has maximum degree at most 2. The proof is the parity count of Theorem P with Step 4 replaced by S1 at the three edge-pairs. It assumes no twin edge. Theorem P is the special case of six edge-pairs. PROVED (choice-free) as `Matrix99.Z2Q0Deg3.noKDeg3`, axioms [propext, Quot.sound].
3. **Reduction.** `Matrix99.Z2Q0Deg3.noInvolution_iff_kdeg2`: hZ2 holds iff no flip84-invariant Conway residual has K of maximum degree at most 2. PROVED (choice-free), axioms [propext, Quot.sound]. This is a reduction. hZ2 stays PENDING.
4. **What it removes.** Up to relabelling, 29 of the 1,044 graphs K on 7 vertices have maximum degree at most 2. Only these remain. Of the 20 open q0 cubes of `10_open_cubes.txt`, the 8 with a vertex of K-degree at least 3 (901, 958, 993, 994, 998, 999, 1005, 1006) no longer matter for hZ2. Their even-quotient CNFs are not refuted. Theorem P′ is a statement about residuals and refutes no CNF. The 12 open cubes that remain are 0, 278, 897, 899, 951, 985, 989, 1002, 1004, 1007, 1008, 1009. Update 2026-10-26: the even-quotient CNF of cube 989 is refuted, PROVED at CNF scope (AGENTS.md §7). The encoding has no Lean bridge, so for hZ2 the type P5 is not yet excluded.
5. **Where it stops.** With two kind-2 edge-pairs at the anchor edge, both the local system on T and the full one-point system are consistent modulo 2, and the local integer program is feasible in 31 of 34 symmetry classes (section 5). For K = ∅ (cube 0) no edge-pair saturates. The one-point systems are consistent there, in 13_q0_parity.md and in one run of the full system here. No statement in this note excludes a residual with K of maximum degree at most 2.

## 1. Housekeeping (Step 0)

- The ten scripts listed in 13_q0_parity.md §8 were copied from `/private/var/folders/.../opencode/q0_parity/` to `scripts/z2_q0_parity/`. `cmp` reports every copy byte-identical to its source. The `.pkl` caches were not copied.
- Cache rebuild into the session scratchpad: `q0_inv.py` for Paley9, Gamma', Gamma3, Gamma4, BvLS (0.1 s, 27.6 s, 0.7 s, 1.6 s, 95.0 s), then `q0_build.py` (56.7 s). The rebuilt `q0_ctl.pkl` (84,799,821 bytes, 363 involutions) is byte-identical to the previous agent's file.
- `q0_perK.py` (6.6 s) reproduces the table of 13_q0_parity.md §4 line by line: rows 915 to 920, GF(2) ranks 789 to 799, every system consistent, every LP feasible.

## 2. S1: one kind-2 edge-pair saturates the disjoint orbits

Notation of `Conway/Z2Quotient.lean` and `Conway/Z2NoTwin.lean`: 42 orbits, 21 edge-pairs, `lo c` and `hi c` are the two orbits over c, `sB X o c = Q X o (lo c) + Q X o (hi c)` is the mass of o on c, and `K2 X c` means `Q X (lo c) (hi c) = 2`.

**S1.** Let c be of kind 2 and let o lie over an edge-pair disjoint from c. Then sB X o c = 1.

Proof. Write x = lo c and x̄ = hi c. So Q(x, x̄) = 2.

1. Row: Σ_w Q(x, w) = 12 (`Q_row`).
2. F1 (`Z2TwoTwin.sB_meetg`, k-general): x has no Q-entry on the orbits over the edge-pairs that meet c, other than x̄. The reason is (Ue) at an edge of c, where the mate already carries the total 2.
3. So x puts mass 12 - 2 = 10 on the orbits over edge-pairs disjoint from c. The same holds for x̄.
4. By the symmetry of Q, the 20 orbits w disjoint from c receive Σ_w (Q(w, x) + Q(w, x̄)) = 20 in total.
5. F2 (`Z2TwoTwin.sB_le1g`, k-general): each such w has Q(w, x) + Q(w, x̄) ≤ 1. This follows from (U) at (x, x̄), where (Q²)(x, x̄) = 4 - 2 - 2 = 0, and from x̄ being the only partner of x.
6. There are exactly 20 such w, since ten edge-pairs avoid the two edges of c and each has two orbits. Twenty terms of at most 1 sum to 20, so each equals 1. ∎

Only step 6 uses k = 14. For m edges the comparison is 2 (2m - 4) against (m - 2)(m - 3), and the two agree only for m = 7 and m = 2. `Z2TwoTwin.sB_oneG`, used by Theorem P and `noTwoTwin`, reached the same conclusion only when every edge-pair through one edge of c is of kind 2.

At the vertex level S1 says the following. If {0, s} is of kind 2, every far vertex avoiding edges 0 and s has exactly one neighbour among the four far vertices over {0, s}. Seen from the point 0, every v ∈ W gets one letter at edge s, as in the twin case of 11_sparse_cubes.md §2.2 item 1.

Consequences (hand-derived, at k = 14, for a kind-2 edge-pair c with orbits x, x̄):

- The 20 orbits disjoint from c split into two colour classes I_x and I_x̄ of 10, by which of x, x̄ they meet. The B-neighbours of x are exactly I_x.
- By (U) at (x, w), an orbit of I_x has Q-mass 3 on I_x and 2 on I_x̄. An orbit over an edge-pair that meets c and differs from c has mass 3 on each class. With {x}, {x̄}, I_x, I_x̄ and the 20 meeting orbits as parts, the partition is equitable. Its quotient has eigenvalues 3 and -4 on the alternating part and 12, 3, -2 on the symmetric part, as required.

Screen (`q0_s1_screen.py`, 140 involutions: Paley9 9, BvLS 20 of 243, Γ′ 3, Γ₃ 27, Γ₄ 81). On all 4,406 kind-2 edge-pairs, F1, F2 and the row identity Σ_{w disjoint} = 2(k - 4) hold. The saturation step fails on every control with m = 11 (4,397 cases), where exactly 36 of the 72 disjoint orbits carry mass 1, as a k = 14 step must. Paley9 (m = 2) has no disjoint orbits. Status of the screen: EXPLORED. Status of S1: PROVED (choice-free).

## 3. Theorem P′

**Theorem P′.** No flip84-invariant Conway residual has three distinct kind-2 edge-pairs through one matching edge.

By relabelling it is enough to treat edge 0 with the edge-pairs {0,1}, {0,2}, {0,3} of kind 2. Notation as in 11_sparse_cubes.md §1: p = 0, p′ = 1, Y = the points 2..13, W = the 60 far vertices avoiding edge 0, Φ(v) = {z ∈ Y : {0, z} ~ v}, Ψ(v) = {z : {1, z} ~ v}, T = {1, 2, 3}, P_T = the points 2..7, N_s(v) = |Φ(v) ∩ E_s| + |Ψ(v) ∩ E_s|. The functions k, m, e_T, E3 and f are those of Theorem P.

Proof.

- Kind 2 at the vertex level. K2 of {0, s} reads X{0,2s}{0,2s+1} + X{0,2s}{1,2s} = 2, that is μ_0(2s) = 2s+1 and ν̃_0(2s) = 2s+1. So μ_0 and ν̃_0 are the twin map on P_T. The proof uses no star value outside P_T.
- Step 1 (k-general). |Φ(v)| = |Ψ(v)| = 2 and Ψ(v) = tΦ(tv).
- Step 2 (k-general, Step A of 13_q0_parity.md). Φ is a bijection from W onto the 2-subsets of Y that are not μ_0-pairs.
- Step 3 (k-general, Step B of 13_q0_parity.md). For points a, x of Y in different edges, #{v ∈ W : a ∈ v, x ∈ Φ(v)} = 2 - [μ_0(x) = a] - [ν̃_0(x) = a′].
- Step 4 (k = 14, the only place). For v ∈ W and s ∈ T, N_s(v) = 1 - [s ∈ base v]. If s ∈ base v, then base v meets {0, s} in s, and F1 (`sB_zero_K2`) gives 0. Otherwise base v is disjoint from {0, s}, and S1 gives 1. Hence e_T(v) + k(v) + k(tv) = 3.
- Step 6 (the count). S = Σ_o f(o) = 27 + 12 + 24 = 63.
  - 27 orbits of W lie outside E3.
  - k(v) = 2 exactly when Φ(v) is one of the 12 pairs of P_T with points in two different edges of T. None of them is a μ_0-pair, because μ_0 is the twin map on P_T. By Step 2 each is Φ(v) for exactly one v.
  - k(v) m(v) = Σ_{s ∈ T, 2s ∈ v} Σ_{r ∈ T} [r ∈ base Φ(v)]. The term r = s is 0, because N_s(v) = 0 when 2s ∈ v. For r ≠ s, N_r(v) ≤ 1 gives [r ∈ base Φ(v)] = |Φ(v) ∩ E_r|. Step 3 then gives 2 for each of the 2 points x of E_r, because μ_0(x) = ν̃_0(x) = x′ is neither 2s nor 2s+1. Six ordered pairs (s, r) give 6 · 2 · 2 = 24.
- Step 7 (parity). Given Step 4 and k(v), k(tv) ≤ 2, every orbit term f(o) is even. This is the case analysis of Theorem P, kernel table `par_data`. So S is even, which contradicts S = 63. ∎

This proof uses less than Theorem P. Theorem P used μ_0 = ν̃_0 = t on all of Y (Steps 2 and 3) and the 1-factor on all six edges (Step 4). The count only reads T. The GF(2) certificate of 11_sparse_cubes.md ("How it was found") already used only rows on T. What was missing was a source for Step 4 on T that does not need a twin edge, and S1 supplies it.

### Lean (Conway/Z2Q0Deg3.lean, Conway/TestZ2Q0Deg3.lean)

| hand step | Lean | inputs |
|---|---|---|
| S1 | `row_disj`, `sB_oneK` | `Q_row`, `sum42`, `sB_owng`, `sB_meetg`, `sB_le1g`, `squeeze`, kernel `disj20` |
| kind 2 at the vertex level | `KT`, `TwinT`, `twinT_of_KT` | `k2_data`, kernel `tA_bs` |
| star facts on T | `nb0T`, `nb1T`, `sum_nb0T`, `sum_nb1T` | `inc`, `tw_data`, kernel `tA_tw` |
| Steps 2 and 3 on T | `c2T`, `c3T` | `sq_eq`, `split3` |
| Step 4 | `sB_valT`, `step4T` | `sB_oneK`, `sB_zero_K2`, `w3_data`, kernel `c3_in0` |
| Step 6 | `wnb10T`, `sum_kkT`, `sum_kk2T`, `sum_kmaT`, `sum_kmT`, `sum_pairsT`, `fo_sumT` | the tables `sum27`, `sum84_data`, `sum60_data`, `d10_data`, `sum8_data`, `sub_data` of Conway/Z2NoTwinEdge.lean |
| Step 7 | `fo_evenT` | `kk_le`, `par_data` |
| edge 0 | `no_kdeg3_edge0`, `noKDeg3Edge0` | |
| any edge, any three edge-pairs | `swap_data`, `pull0_data`, `K2_pull`, `pperm_left`, `pperm_tw`, `noKDeg3` | `swapE` and `swap_*` of Conway/Z2NoTwinEdge.lean, `Z2Cases.relabel`, `rho_flip` |
| reduction | `noInvolution_iff_kdeg2` | `noInvolution_iff_noFlipResidual` |

The relabelling has two stages. `swapE i` moves edge i to edge 0. Then `pperm (ep0 s1 s2 s3)`, the point permutation of the edge map etr 1 s1 ∘ etr 2 u2 ∘ etr 3 u3, fixes edge 0 and sends the edges 1, 2, 3 to s1, s2, s3. Its inverse is the reversed composition (`ep0_ei0`, `ei0_ep0`), so injectivity, surjectivity and compatibility with the twin map are general lemmas. Two kernel checks remain, `swap_data` (7 × 21 cases) and `pull0_data` (216 tuples × 3 edge-pairs). The tables of Conway/Z2NoTwinEdge.lean are reused unchanged.

The test file restates the four main statements against the upstream definitions. It decodes `KT` (`KT_decode`, `KT_reps`) and checks the counts behind S1, ten disjoint edge-pairs per edge-pair (`disj_audit`) and six edge-pairs per edge (`through_audit`). It has two controls. `hyp_satisfiable` shows that the hypothesis alone holds for the all-ones matrix, and `noTwinEdge_of_deg3` derives Theorem P from Theorem P′. It also audits the relabelling data (`ep0_audit`, `swb_audit`, `etr_audit`).

Verification (Lean 4.33.1, worktree `.worktrees/hz2-cubes`; no other lake or lean process ran):

```bash
lake build --no-build Conway.Z2NoTwinEdge   # All targets up-to-date (38 jobs)
lake env lean Conway/Z2Q0Deg3.lean          # rc 0, 6.5 s, peak footprint 506 MiB
lake build Conway.Z2Q0Deg3                  # Built Conway.Z2Q0Deg3 (6.7 s), peak 545 MiB
lake build Conway.TestZ2Q0Deg3              # Build completed successfully, peak 207 MiB
```

| file | theorems | [propext, Quot.sound] | [propext] | no axioms |
|---|---|---|---|---|
| Conway/Z2Q0Deg3.lean | 39 | 32 | 4 | 3 |
| Conway/TestZ2Q0Deg3.lean | 14 | 7 | 6 | 1 |

A script compared each docstring with the printed `#print axioms` line and found no mismatch. Neither file contains `sorry`, an `axiom` declaration, `native_decide`, `by_cases`, `grind` or `Classical`. The build warnings in the log all come from replayed upstream modules (Z84Subconstituent, OrbitQuotient, SquareZeroTrace, Z84Relabel, CharIntegrality, Z3FpfCNF); none comes from the two new files. The root module `Conway.lean` does not import them, because this task allowed no edit of existing files. Importing them is an integration step.

Lean lessons, for AGENTS.md §5 (not edited here):

- A single `decide +kernel` over `∀ i s1 s2 s3 : Fin 7` with `List.find?`-based maps exceeded 2 GiB (killed at 2,053 MiB after 22.5 s). One edge at a time costs about 215 MiB above the import baseline. Within one file the footprint grows with the number of such declarations: two of them peaked at 704 MiB. The two-stage relabelling above needs one check over 216 tuples, and the whole file peaks near 0.5 GiB.
- `etr 0 i i = 0` for a variable `i` is not closed by `unfold etr; split <;> rfl`. The kernel-checked `etr_snd : ∀ x y, etr x y y = x` closes it.

### Screens and the independent re-check

`q0_s1_screen.py` evaluated every step of the proof on the controls, computed from the residual matrix X, at every edge i of K-degree at least 3, with up to six triangles T of K-neighbours per edge and anchor point 2i. That gives 7,242 (involution, edge, triangle) cases, including the non-twin edges of K-degree 4 and 6 in Γ₃ and Γ₄. Results:

- |Φ| = |Ψ| = 2, Ψ = tΦ(t·), and the cached Φ agree in all 7,242 cases.
- μ_p and ν̃_p are twin on P_T in all cases.
- Step 2 gives a bijection in all 7,242 cases, and Step 3 on P_T holds in 173,808 instances.
- F1 holds in 782,136 instances and F2 in 3,128,544.
- S = (m - 1)(m - 2) - 3 + 12 + 24 = 123 at m = 11, computed from Φ, in all cases.
- f(o) is even on every orbit where e_T + k + k′ = 3, in all cases.
- The k = 14 step fails in all 7,242 cases (1,564,272 failing (v, s) pairs, 543,150 orbits without e_T + k + k′ = 3), as it must at k = 22.

`q0_deg3_recheck.py` shares no code with the search scripts. It sums the 51 rows of the certificate directly: 27 orbit rows, the 12 Step 2 rows of the cross pairs of P_T, and the 12 Step 3 rows (2s, x) with x in another edge of T. Over the 600 options that Step 4 allows, every summed coefficient is even and the summed right-hand side is 63. The T-local GF(2) search (`q0_tlocal_gf2.py sat3`) found this same certificate: 27 orbit, 12 Step A and 12 Step B rows. Status of the screens: EXPLORED. Status of Theorem P′: PROVED (choice-free).

Re-check of what this note takes from 13_q0_parity.md, which is unaudited. It uses Steps A and B only. Both were re-derived by hand above and are proved in Lean as `c2T` and `c3T` on T. Step C (the defect formula Δ) was not used and not audited.

Correction to earlier notes. 13_q0_parity.md §3 Step D and §6.1 say that the per-orbit evenness of Theorem P needs a quotient-twin edge, so that q0 offers no local k = 14 input. That is false as stated. The evenness on T needs the three kind-2 edge-pairs {0, s}, s ∈ T, and nothing more (S1). The statement remains true for K = ∅, and for edges of K-degree at most 2 as far as section 5 reaches. 13_q0_parity_lean_interface.md is right that `sB_oneG` has no call site in q0. `sB_oneK` replaces it whenever K ≠ ∅.

## 4. What Theorem P′ removes

- Residuals whose kind-2 graph K has a vertex of degree at least 3. These include cases q1 and q2, so Theorem P and `noTwoTwin` follow from it (`noTwinEdge_of_deg3`).
- In the cube split of 10_twin_count.md, every cube whose K has a vertex of degree at least 3. Among the 20 open q0 cubes these are 901, 958, 993, 994, 998, 999, 1005 and 1006. For hZ2 their CNFs need no refutation. The CNFs themselves stay open. They encode the even quotient, and Theorem P′ refutes no CNF.
- What remains are the 29 graphs on 7 vertices with maximum degree at most 2, the disjoint unions of paths and cycles. Twelve of them are the open cubes 0 (∅), 1009 (P2), 1002 (2P2), 1008 (P3), 897 (3P2), 985 (P3 + P2), 1004 (P4), 1007 (C3), 278 (P3 + 2P2), 899 (P4 + P2), 951 (2P3) and 989 (P5). The other 17 (C3 + P2, C4 and the 15 types with at least five kind-2 edge-pairs) are not in `10_open_cubes.txt`. By 10_twin_count.md each was closed by pysat in sweep 1 without DRAT (EXPLORED) or later certified with DRAT on the Python CNF. I did not match them against `kc/index.tsv`.

## 5. Edges of K-degree 2: what was tried and why it stops

Anchor point 0. The edge-pairs {0,1} and {0,2} are of kind 2, and no other edge-pair through edge 0 is. Let T = {1, 2, r}. S1 gives the letters at edges 1 and 2 but not at r.

**The count (hand-derived, not machine-checked).** The steps of section 3 give S = Σ_o f(o) = 64 + δ_{2r} - ε - (1 - ε) m(v₀). Here ε = [μ_0(2r) = 2r + 1], and v₀ is the vertex with Φ(v₀) = E_r, which exists iff ε = 0 (Step 2). The term δ_{2r} = #{v ∈ W : 2r ∈ v, 2r ∈ Φ(v)} is the term B′ of 13_q0_parity.md. It equals [μ_{2r}(0) ≠ 1], because the only candidate is v = {2r, μ_{2r}(0)}, and it equals 1 - [ν̃_0(2r) = 2r + 1] by the cross identity. The companion term #{v ∋ 2r : 2r + 1 ∈ Φ(v)} = 1 - ε comes from incidence at 2r for {0, 2r + 1}. The new terms come from Φ(v) ∩ E_r. For ε = 1 and δ = 0, that is {0, r} of kind 2, this is 63 again.

**The parity of f(o) (`q0_fpar_table.py`, EXPLORED).** Over every orbit pattern with letters at 1, 2, f(o) is even on all 700 patterns with c_r = 1 and odd on all 288 with c_r = 3. Here c_r = [r ∈ base v] + [r ∈ base Φ(v)] + [r ∈ base Ψ(v)]. For c_r = 0 the split is 73 even and 73 odd, and for c_r = 2 it is mixed. So f mod 2 is not a function of the defect at r. The total S does not fix the number of odd orbits unless something else counts the patterns with c_r ∈ {0, 2}.

**Searches for that count (all EXPLORED).**

| system | rows | verdict |
|---|---|---|
| T-local GF(2), T = {1, 2} only (`q0_tlocal_gf2.py sat2only`) | 68 rows, 258 options | consistent |
| T-local GF(2), T = {1, 2, 3}, edge 3 free (`sat2`), with the k = 14 row Σ_o r_3(o) = 30 | 118 rows | consistent in all 961 cases (34 symmetry classes) |
| T-local integer program, same rows plus row sums and the capacity (U) at the mate pairs over {0, s} (`q0_tlocal_milp.py sat2`, 10 s per class) | 127 rows | feasible in 31 classes (930 cases), infeasible in 3 (31 cases) |
| as above, plus Step B for every own point a ∈ Y (`allB`) | 163 rows | 27 classes feasible, 3 infeasible, 4 at the time limit |
| full one-point orbit options (A, B) = (Φ(v), Φ(tv)) on all of Y, every exact row: Step A, Step B, B′, C4 including the partner rows, capacity at every {0, s} (`q0_onepoint_deg2.py`) | 384 rows, 21,888 options, rank 226 | consistent in 6 of 6 random cases (seeds 1, 11) |
| positive control: the same full system with three kind-2 edge-pairs (`q0_onepoint_deg2.py 2 7 3`) | 384 rows, 10,368 options, rank 121 | inconsistent in 2 of 2 cases, as Theorem P′ requires |
| the same full system with no kind-2 edge-pair at edge 0 (`q0_onepoint_deg2.py 1 3 0`) | 384 rows, 108,000 options, rank 265 | consistent in 1 of 1 random case |

The three infeasible classes of the integer program have μ_0 and ν̃_0 on E_3 equal to the twin map, which is Theorem P′, or crossed, with ν̃_0(6) = μ_0(7) and ν̃_0(7) = μ_0(6) both outside P_T. Write α = μ_0(6) and β = μ_0(7). In the crossed case the orbits of {0, α} and {0, β} each meet both orbits over {0, 3}, so they use the whole budget 2 of (U) at that mate pair, and no orbit of W meets both. This is a computer verdict on a relaxation (30 of 961 cases). It was not turned into a hand argument and excludes nothing. The full one-point runs sample 6 of about 10⁴ possible star data on edges 3 to 6, so their verdict is a sample, not an enumeration.

**Obstacle.** With two kind-2 edge-pairs at the anchor edge, the k = 14 input on T is S1 at two edges. The count of Theorem P needs a third saturated edge in T. No identity of the one-point system determines the parity of the defect orbits. The obstruction for an edge of K-degree 2, if one exists, has to use the far-far adjacency A_W or a second anchor point. For K = ∅ there is no S1 at all. There the one-point systems of 13_q0_parity.md are consistent, and so is the full orbit-option system of the table in the one case run.

## 6. Other identities, screened and not constraining

These came up while looking for a k = 14 input. Each one is k-general in form (k = 2m), holds on the controls, and excludes nothing.

Line L₀ = {a, 0, 1}. N(L₀) is the set of 36 vertices with exactly one neighbour on L₀. W is the set of 60 vertices with none. C is the W × N(L₀) adjacency, A_N the adjacency inside N(L₀) (a cubic graph, determined by μ_0 and β_0), and A_W the adjacency inside W.

- INT: A_W C = 2J - C(I + A_N). This is λ and μ between W and N(L₀).
- CTC: CᵀC = (k - 2)I + 2J - B_parts - A_N - A_N², with B_parts = [same neighbour on L₀].
- SPEC: apart from k - 6, every eigenvalue of A_W is r, s, or -1 - α for an eigenvalue α of A_N on the complement of the three part indicators. A value α drops out exactly when (k - 2) - α - α² = 0. At k = 14 that is α = 3, since a cubic graph has no eigenvalue -4. The trace then fixes the multiplicities. The eigenvalue 3 occurs 18 times and -4 occurs 8 + n₃ times, where n₃ + 1 is the number of components of A_N. The t-even and t-odd parts each take 9 of the 18 (hand-derived, not screened). At k = 22 the screen finds 72.
- LINE: v ∈ W lies on (m - 6) + d₂(v) + n₀(v) lines inside W. At k = 14 that is at least 1.
- TW: #lines inside W = 32 - c_p at k = 14, with c_p = #{z : ν̃_p(z) = z′}.

Screen (`q0_line_screen.py`, 131 controls with m = 11): INT, CTC, SPEC, LINE and TW hold in all 131. All traces of A_W up to the third power are fixed by the line data, so the spectrum gives no condition at one line.

## 7. The candidate directions of the brief

- (a) Far-far adjacency in W. Of 11_sparse_cubes.md §2.2, items 1 and 2 survive for each kind-2 edge-pair {0, s}. Every v ∈ W has a letter at s (S1), and INT shows that the six letter classes at s give an equitable partition of A_W. For example, a vertex with letter (own, z), (Φ, z), (Φ, z′) or (Ψ, z) has one neighbour in the class (Φ, z), and a vertex with letter (own, z′) or (Ψ, z′) has two. This is hand-derived from INT and S1. The controls cannot test it, because S1 fails at k = 22. Items 3 to 5 needed letters at all six edges. Nothing survives for K = ∅.
- (b) Lines at the vertex level. LINE and TW of section 6. They are consistent and give no contradiction.
- (c) Two-point systems. Not built. Section 5 shows that the full one-point system at an edge of K-degree 2 is consistent modulo 2. A second point is the next system to try, together with A_W.
- (d) Case split on one edge. K-degree at least 3 is excluded (Theorem P′). For K-degree 2, section 5. For K-degree at most 1, only one S1 per edge, and no count was found.

## 8. Status of every claim

| claim | status |
|---|---|
| copied scripts identical to their sources; rebuilt cache identical; §4 table of 13_q0_parity.md reproduced | EXPLORED (direct comparison) |
| S1, `Z2Q0Deg3.sB_oneK` | PROVED (choice-free), axioms [propext, Quot.sound] |
| Theorem P′ at edge 0, `no_kdeg3_edge0`, `noKDeg3Edge0` | PROVED (choice-free), axioms [propext, Quot.sound] |
| Theorem P′, `noKDeg3` | PROVED (choice-free), axioms [propext, Quot.sound] |
| hZ2 iff no residual with K of maximum degree at most 2, `noInvolution_iff_kdeg2` | PROVED (choice-free), axioms [propext, Quot.sound]; a reduction |
| Theorem P from Theorem P′, `TestZ2Q0Deg3.noTwinEdge_of_deg3` | PROVED (choice-free), axioms [propext, Quot.sound] |
| screens of S1 and Theorem P′ on the controls; independent re-check of the certificate | EXPLORED |
| colour classes and equitable partition at a kind-2 edge-pair (section 2) | hand-derived |
| 29 remaining types of K; 8 open cubes no longer needed for hZ2 | counted by a generating function; the CNFs stay open |
| count S for an edge of K-degree 2 (section 5) | hand-derived, not machine-checked |
| f-parity table; T-local and one-point GF(2), MILP verdicts (section 5) | EXPLORED |
| INT, CTC, SPEC, LINE, TW (section 6) | hand-derived; screened on 131 controls (EXPLORED) |
| even/odd multiplicities 9 + 9 (section 6) | hand-derived, not screened |
| equitable letter partition at a kind-2 edge-pair through 0 (section 7 (a)) | hand-derived |
| residuals with K of maximum degree at most 2, in particular K = ∅ | PENDING |
| case q0 | PENDING |
| hZ2 | PENDING |

## 9. Reproduction

From the worktree root. `SP` is the session scratchpad, `CTL` the rebuilt cache.

```bash
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_perK.py
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_inv.py . BvLS $SP/cache
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_build.py . $SP/cache $CTL
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_s1_screen.py $CTL 20
python3 -I scripts/z2_q0_parity/run_child.py 120 -- python3 -I scripts/z2_q0_parity/q0_deg3_recheck.py
python3 -I scripts/z2_q0_parity/run_child.py 120 -- python3 -I scripts/z2_q0_parity/q0_tlocal_gf2.py sat3
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_tlocal_gf2.py sat2
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_tlocal_milp.py sat2 10
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_onepoint_deg2.py 3 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_onepoint_deg2.py 2 7 3
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_onepoint_deg2.py 1 3 0
python3 -I scripts/z2_q0_parity/run_child.py 60 -- python3 -I scripts/z2_q0_parity/q0_fpar_table.py
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_parity/q0_line_screen.py $CTL 20
lake build Conway.Z2Q0Deg3          # one target per lake build
lake build Conway.TestZ2Q0Deg3
lake env lean Conway/Z2Q0Deg3.lean  # prints the #print axioms lines
```

`q0_inv.py` runs once per graph (Paley9, Gamma', Gamma3, Gamma4, BvLS). The other `q0_tlocal_milp.py` variants of section 5 are `sat3 10`, `sat2 10 allB` and `sat3 10 allB`.

## 10. Files

| file | content |
|---|---|
| `Conway/Z2Q0Deg3.lean` | S1, Theorem P′, the reduction `noInvolution_iff_kdeg2` |
| `Conway/TestZ2Q0Deg3.lean` | statement pins, decoding, controls, relabelling audits |
| `scripts/z2_q0_parity/q0_{inv,build,screen,bits,rows,audit,gf2,milp,perK,parity_census}.py` | the ten scripts of 13_q0_parity.md §8, copied unchanged |
| `scripts/z2_q0_parity/q0_s1_screen.py` | screens of S1 and of every step of Theorem P′ |
| `scripts/z2_q0_parity/q0_deg3_recheck.py` | independent re-check of the Theorem P′ certificate |
| `scripts/z2_q0_parity/q0_fpar_table.py` | the parity table of f(o) at an edge of K-degree 2 (section 5) |
| `scripts/z2_q0_parity/q0_tlocal_gf2.py`, `q0_tlocal_milp.py` | T-local searches (section 5) |
| `scripts/z2_q0_parity/q0_onepoint_deg2.py` | full one-point GF(2) system at an edge with NSAT kind-2 edge-pairs: 2 (section 5), 3 (positive control), 0 (no kind-2 edge-pair at that edge) |
| `scripts/z2_q0_parity/q0_line_screen.py` | the identities of section 6 |

hZ2 stays **PENDING**. Case q0 is reduced to residuals whose kind-2 graph has maximum degree at most 2. Of the 20 open q0 cubes, 12 remain open, and nothing here excludes a residual with K = ∅.
