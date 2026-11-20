# Note 53. The isolated line (prompt 41): no candidate passed the filter

No candidate passed §5. Statement IL is **PENDING**, each of r00–r07 is **PENDING**, and hZ2 is **PENDING**. Prompt 41 §6 allows Lean only after §5 has passed, so no Lean file was written.

Date 2026-11-04. Worktree `.worktrees/hz2-cubes`, branch `feat/hz2-cube-and-conquer`, nothing committed. Scripts are in `scripts/z2_isolated_line/`. Logs and the scratch record `candidates.md` are in `~/conway_scratch/isolated_line_20261104/`. The controls are the 363 involutions of `~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl`: Paley(9) 9, BvLS 243, Γ′ 3, Γ₃ 27, Γ₄ 81. Every Python run went through `scripts/z2_q0_parity/run_child.py` at nice 19 with a 280 s limit, with the one exception recorded in §8.

Statement IL. For a flip84-invariant Conway residual X, every line e through a has κ_e ≥ 1, that is, some s ≠ e has `K2 X (bidx e s)`.

## Short answer

| Candidate | Lead | Stopped at | Reason |
|---|---|---|---|
| C1 | 2.1, far-line row | step 3 | No step derives a component of A_N(L) from the star. The star fixes 10 or 14 of the 36 vertices of N(L), and the rest needs A_W. |
| C2 | 2.2, grids off a | step 2 | Its mechanism M2 fails on the controls. |
| C3a | 2.3, σ at the isolated line | step 3 | σ exists on eight K = ∅ star classes that satisfy every single-star law. |
| C3b | 2.3, σ with Step B | step 3 not reached | The exact search did not decide four classes in 60 s each. Apart from the star class, nothing in C3b depends on κ_e = 0. |
| C4 | 2.4, partner pairing | step 1 | Its counts are identities of the star data, and the rest is one-point rows with cross links. The bookkeeping is satisfiable on all eight types. |

No candidate excludes any of r00–r07 (§7).

One property of the controls limits every lead. Every control line has κ_e ≥ 1, and no control star has an A or B edge: `partner_screen.py` counts 0 orbits over an L base on all 363 involutions. At an isolated line every other edge is A, B or Z. The controls never exercise the labels that an isolated line is made of.

## 1. Notation

N(a) = {0, …, 13}, the lines through a are E_e = {2e, 2e+1}, x′ = x xor 1, and m = 7. At a line e put p = 2e. P is the set of the 12 points off E_e. W is the set of the 60 far vertices avoiding E_e, which form 30 t-orbits, and V_e is the set of the 24 far vertices over E_e. μ = μ_p and ν = ν̃_p are the star involutions at p (MUFPF). For v ∈ W, Φ(v) = {x ∈ P : {p,x} ~ v}. S is the set of the 60 non-μ-pairs of P. O, I, K = O ∩ I, A = O − K, B = I − K and Z label the six other edges at p, κ_e = |K(e)|, and Fix = {x ∈ P : μx = νx}. The controls have m = 11 and k = 22, with 20 points in P and 180 far vertices in W.

An identity called k-general below uses λ = 1, μ = 2 and the involution, and no value of k. Each was derived by hand and screened on all 363 control involutions by two methods. A screen is EXPLORED. None is formalized.

## 2. C1 (lead 2.1): the far-line row

Candidate, written before computing. Let κ_e = 0. Then for some far line L through V_e, the star (μ_p, ν_p) forces a component G of A_N(L) with |G ∩ P(L)| ≠ |G|/6. This contradicts the a-row of note 25 §3.3 at k = 14.

Inputs, all k-general except the a-row:
- F1. For u off E_e with ν_p(u) ≠ u′, the far vertices {p,u} and {p′, ν_p(u)′} are adjacent, and the third vertex of their line L_u lies in W. The L_u are exactly the far lines with two vertices in V_e.
- F2. In A_N(L_u), p and p′ lie in one cell.
- F3. The component of p in A_N(L_u) is more than one cell.
- LL1, Cells and LL2 of note 25.

Filter.
1. Linearity passes. The components of A_N(L) are not a linear function of the option bits.
2. Soundness passes. `farline_screen.py --method 1` and `--method 2` find 0 failures of F1, F2, F3, LL1, Cells, LL2 and STAR on all 233,640 far lines of the 363 involutions, 660 per record at m = 11 and none on Paley(9). Their digests are identical. Logs: `farline_m1.{json,log}`, `farline_m2.{json,log}`, `farline_compare.log`.
3. Stops. The step that would use κ_e = 0 is "the star forces a component", and no such step exists. Of the 36 vertices of N(L), the star at p fixes the adjacencies of 10 on a line L_u and of 14 on the other lines. The remaining vertices lie in W, and their adjacencies are A_W data. On every control, A_N(L) is disconnected at every far line through V_e (`farline_compare.log`, 12 rows, all with connected = 0). So the line law is never vacuous there, but no rule reads a component off the star.

## 3. C2 (lead 2.2): grids off a

Candidate, written before computing.
- C2a. If κ_e = 0, no grid off a contains p or p′.
- C2b, at k = 14. Every point of N(a) lies in a grid.

Together they would give a grid through a that contains p, so κ_e ≥ 1. The proposed mechanism for C2a was M2: every grid off a through p contains a twin point line l_u = {p, {p,u}, {p, μ_p u}}, μ_p u = u′. M2 gives C2a only when e has no A edge.

Filter.
1. Linearity passes. The existence of a grid is not linear in the option bits.
2. Stops. `grids_screen.py --method 1/2` and `grids_u4_stats.py` find grids off a through p with no twin point line. There are 1,296 on Γ₃ at κ_e = 2, 3,024 on Γ₃ at κ_e = 4, 9,720 on Γ₄ at κ_e = 4 and 5,832 on Γ₄ at κ_e = 6. So M2 is false. Logs: `grids_m1.{json,log}`, `grids_m2.{json,log}`, `grids_compare.log`, `grids_u4_m1.{json,log}`, `grids_u4_m2.{json,log}`.

The other inputs held with 0 failures:
- GT1, GT2, GT4 and GT5;
- K read from the grids through a equals the cache K, and the degree of L0 equals κ_e;
- the grid cells lie in W, and g_p = g_{p′}.

The grid totals 1, 1,485, 405, 621 and 837 agree with note 22 §1.4. GT3 and GT6 are k = 14 statements. They fail at k = 22, 132,216 and 139,344 times, as note 23 §4 says they must.

C2b has no proof, and the controls cannot test a k = 14 statement. A side observation, g_p = |K| − κ_e, holds on BvLS, Γ₃, Γ₄ and Paley(9) but not on Γ′. There g_p = 9 at 60 of the 66 points, while |K| − κ_e = 45. It is not an identity.

## 4. C3a (lead 2.3): σ at the isolated line

Identities, k-general:
- N0. No far vertex is adjacent to its t-image.
- N1. Φ is a bijection from W onto S.
- N2. For x, z ∈ P, N_xz = #{v ∈ W : {p,x} ~ v ~ {p′,z′}} = 2 − [z = νx] − [z = x′] − [z = νμx] − [z = μνx].
- N3. σ = Φ t Φ⁻¹ is a fixed-point-free involution of S, and N = Σ_{T ∈ S} 1_T 1_{σT}ᵀ.
- N4. N_xx = 2 − 2[x ∈ Fix], and the σ-orbits {T, σT} with |T ∩ σT| = 1 are in bijection with P − Fix.

Candidate, written before computing. Let m = 7 and κ_e = 0, and take any star (μ, ν) that satisfies MUFPF, has no common twin pair and satisfies the single-star laws of note 29 at κ_e = 0. The laws are the block pattern (6), (4,2) or (2,2,2), G1, G2, G3, P0, Law O, and N ≥ 0. Then S has no fixed-point-free involution σ with N = Σ_T 1_T 1_{σT}ᵀ.

Filter.
1. Linearity passes. The existence of a permutation σ is an integrality condition. Its LP relaxation was not tested.
2. Soundness passes. `nmatrix_screen.py --method 1` counts N in the graph and reads μ, ν and Φ from it. `--method 2` builds N from the cache Φ and flip. Both compare N with the formula on the cache star. N0 to N4 have 0 failures on all 363 involutions, at every line with W nonempty; Paley(9) has W empty. The two outputs agree on every field, including the digests of all N matrices. Logs: `nmatrix_m1.{json,log}`, `nmatrix_m2.{json,log}`, `nmatrix_compare.log`.
3. Stops. The step that uses κ_e = 0 is "no σ exists", and it is false.
   - `kempty_classes.py` lists the 3,132 K = ∅ star classes at edge 0 produced by `scripts/z2_kempty_stars/star_classes.py`. The pattern law removes the 66 classes of pattern (3,3), N ≥ 0 removes 218 more, and 2,848 remain (`kempty_classes.{json,log}`).
   - `sigma_search.py`, with a node limit of 20,000, searched the 31 law-passing classes among classes 0 to 39. Order 1 found σ on classes 7, 9, 21, 23, 24, 26 and 28, and order 2 on classes 7 and 32. The other searches hit the node limit. No search returned "no σ", so no verdict needed a second order. Logs: `sigma_probe.{jsonl,log}`, `sigma_probe_o2.{jsonl,log}`.
   - Every σ was re-verified by recomputing B Σ Bᵀ against a second evaluation of the formula.
   - All eight classes satisfy every single-star law. Seven have Fix = ∅, and class 32 has |Fix| = 2.

   Class 7, on the local points 0 to 11 with twin x xor 1, has μ = [1,0,3,2,5,4,7,6,10,11,8,9] and ν = [2,3,0,1,6,8,4,9,5,7,11,10]. So O = {0,1,2,3}, I = {5}, the blocks are {0,1} and {2,3,4,5}, and Fix = ∅.

## 5. C3b (lead 2.3, strengthened): the star-only one-point system

Identity (B), k-general. It counts the common neighbours of a point z ∈ P and the far vertex {p,x}:
R(z,x) = #{v ∈ W : z ∈ v, x ∈ Φ(v)} = 2 − [x = z] − [x = z′] − [x = μz] − [x = νz′].

Candidate, written before computing. Let m = 7 and κ_e = 0, and take any star as in C3a. Then there is no bijection Φ: W → S that satisfies (B) for all z, x ∈ P and #{v ∈ W : x ∈ Φ(v), z ∈ Φ(τv)} = N(x,z) for all x, z ∈ P. These are all the λ and μ conditions on pairs from N(a), V_e and W that involve neither A_W nor the star at another anchor. Together they are the star-only part of the one-point system of notes 16, 19 and 22, without pins.

Filter.
1. Linearity passes. A bijection is an integrality condition.
2. Soundness passes.
   - `rmatrix_screen.py --method 1` reads Φ from the graph, and `--method 2` reads it from the cache.
   - (B) and the degrees of the graphs H_x of §9 have 0 failures on every line of the 363 involutions.
   - The two outputs agree on every field. Logs: `rmatrix_m1.{json,log}`, `rmatrix_m2.{json,log}`, `rmatrix_compare.log`.
   - A third check: `phi_anneal.py` scores the cache Φ of Γ₄ record 300 at line 0 at cost 0 (`anneal_ctl300.log`).
3. Not reached. The step that would use κ_e = 0 is "no Φ exists for any law-passing K = ∅ class", and it was not decided.
   - `phi_search.py --order 1` is an exact cover with multiplicities over the orbit options (Φ(v), Φ(τv)). It ran for 60 s on each of classes 7, 32, 9 and 21. It had 44,448 to 60,189 options, visited 284,889 to 385,512 nodes, and found neither a solution nor a refutation (`phi_probe.{jsonl,log}`).
   - Simulated annealing (`phi_anneal.py`) failed its calibration. On the Γ₄ control line, where the cache Φ has cost 0, it ended at cost 136 to 190 (`anneal_ctl300.log`, `anneal_ctl300_long.log`). It was therefore not run at m = 7.

Status EXPLORED, inconclusive. Integer feasibility of the one-point system was never decided; note 22 §6.3 and note 37 §7.7 record MILP time limits. Apart from the star class, nothing in C3b depends on κ_e = 0. The same system exists at every line of every control, and the cache Φ solves it there. A heuristic count compares 60! ≈ 2^272 bijections with about 330 bits of cell constraints and suggests the system is overdetermined at m = 7. The heuristic is not evidence, and it does not separate κ_e = 0 from κ_e ≥ 1.

## 6. C4 (lead 2.4): the partner pairing

Notation. π is the partner map on the 42 far orbits. π(O) is the orbit of the two common neighbours of y and ty for y ∈ O (`Z2Partner.partner`). At a line e, O_x = {{p,x}, {p′,x′}} for x ∈ P; these are the 12 orbits over E_e. The counts at e are:
- f_e, the number of non-twin common pairs of (μ_p, ν_p);
- g_e, the number of x ∈ P such that the base of π(O_x) contains edge(x) and not e;
- c3(e), the number of x such that the base of π(O_x) is disjoint from {e, edge(x)}.

D is the number of partner pairs with disjoint bases.

Identities, k-general:
- P1. π is a fixed-point-free involution, and Q(O, O′) = |N(y) ∩ O′| equals 2 exactly when O′ = π(O).
- P2. π(O_x) = O_{μx} if x ∈ Fix. Otherwise π(O_x) is the W-orbit {v, tv} with Φ(v) ∩ Φ(tv) = {x}.
- P3. The two orbits over a base are partners exactly when the base is in K.
- P4. 2(m−1) = 2κ_e + 2f_e + g_e + c3(e). Non-twin Fix points lie on Z edges, so f_e ≤ z_e. Orbits over an L base are in case 3.
- P5. Σ_e c3(e) = 4D with D = m(m−1)/2 − |K| − Σ_e f_e, and Σ_e g_e = 2 Σ_e f_e.

Candidate, written before computing. At κ_e = 0, P1 to P5 together with `noKDeg3` are inconsistent for each of r00–r07.

Filter.
1. Stops.
   - κ_e, f_e and z_e are functions of the star at p. Write Fix_nt for the set of non-twin Fix points. Then g_e = Σ_{s ≠ e} |Fix_nt(2s) ∩ E_e| is a function of the stars at the other lines.
   - P4 and P5 are identities among these functions. Each non-twin Fix point of the star at 2s lies on exactly one line e ≠ s, so Σ_e g_e = Σ_s |Fix_nt(2s)| = 2 Σ_s f_s. Then Σ_e c3(e) = 4D follows from P4 and the formula for D. The identities constrain nothing beyond the stars.
   - What remains is that π exists with this case structure and that both ends of an orbit see the same touching orbit. That uses the diagonal C4 rows N_xx = 2 − 2[x ∈ Fix] at each anchor, and the cross links of note 22 §4, which read the bit X({p,x}, v) at the anchors p and x.
   - These are rows of the one-point system with cross links. Status: no argument.

The screen had been planned before step 1 was settled, so steps 2 and 4 were computed as well.

2. Step 2 is the control screen.
   - `partner_screen.py --method 1` takes π from N(y) ∩ N(ty) in the graph.
   - `--method 2` builds π from the cache stars: from Fix at either end of the orbit, and otherwise from the touching W-orbit of the cache Φ. It computes the counts by the formulas above.
   - P1 to P5 have 0 failures on the 363 involutions. The two outputs agree on every field, including the π digests. Logs: `partner_m1.{json,log}`, `partner_m2.{json,log}`, `partner_compare.log`.
   - The L-base clause of P4 is vacuous, since no control has an A or B edge.

   The values per line are:

   | Graph | Lines, (κ_e, f_e, g_e, c3(e)) × count | \|K\| | Σf | D |
   |---|---|---|---|---|
   | Paley(9) | (1,0,0,0) × 2 | 1 | 0 | 0 |
   | BvLS, Γ′ | (10,0,0,0) × 11 | 55 | 0 | 0 |
   | Γ₃ | (4,0,4,8) × 8, (2,8,0,0) × 2, (10,0,0,0) × 1 | 23 | 16 | 16 |
   | Γ₄ | (6,4,0,0) × 6, (4,0,12,0) × 4, (10,0,0,0) × 1 | 31 | 24 | 0 |

4. Step 4 is the scope check, by `scope_pairing.py` (`scope_pairing.log`).
   - For each of r00–r07 it builds a fixed-point-free involution π of the 42 orbits. The two orbits over each K base are paired with each other, and every other orbit is paired across disjoint bases. Then f = g = 0, c3(e) = 12 − 2κ_e and D = 21 − |K|.
   - It uses two methods: augmenting paths on the bipartite double cover, and backtracking over the orbits from the other end. Both succeed on all eight types. A check of each π from scratch finds 0 failures.
   - A first run reported D = 0 because of a script bug. Frozensets compare by inclusion, so `min` and `max` of a pair were not well defined. The bug was fixed before the logged run.
   - At κ_e = 0, stars with f_e = 0 exist. By the stored field and by recomputation from (μ, ν), 1,759 of the 2,848 law-passing K = ∅ classes have Fix = ∅. They include the C3a classes 7, 9, 21, 23, 24, 26 and 28.
   - Only f = g = 0 was tried. Whether stars with κ_e ∈ {1, 2} and f_e = 0 exist was not checked.

## 7. The eight types, for every candidate

"Not excluded" means that the candidate gives no contradiction for the type.

| Type | K | Isolated lines | C1 | C2 | C3a | C3b | C4 | State |
|---|---|---|---|---|---|---|---|---|
| r00 | ∅ | 7 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r01 | P2 | 5 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r02 | P3 | 4 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r03 | 2P2 | 3 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r04 | C3 | 4 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r05 | P4 | 3 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r06 | P2+P3 | 2 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |
| r07 | 3P2 | 1 | not excluded | not excluded | not excluded | not excluded | not excluded, bookkeeping satisfiable | **PENDING** |

## 8. Process notes and corrections

1. The scratch record first gave 234,180 far lines for C1. `farline_m1.log` gives 160,380 + 1,980 + 17,820 + 53,460 = 233,640. The record is corrected.
2. One rule deviation. The comparison of the grids_u4 rows of the two methods ran as `cmp <(python3 -I -c …) <(python3 -I -c …)`. That is two Python processes in parallel and outside run_child. Later comparisons used `compare_methods.py` through run_child.
3. Prompt §2.3 says that note 50 §2 shows that every sum linear in the one-point options lies in the span of the one-point rows. Note 50 §2 shows this for two candidates of prompt 39, numbers 1 and 4. The general statement is in note 22, in item 3 of its short answer and in §3.2 to §4.
4. Prompt §3 lists the MILP among the anchor systems that "are consistent on every sparse type". For the MILP, the claim is false according to the current state of the repository.
   - Note 22 §6.3 found no integer one-point solution on any draw. It also proved no LP-feasible draw integer-infeasible.
   - Note 37 §7.7 reached the 1,800 s limit on all seven one-point MILPs.
   - Note 51 reached its 10 s limit on its LP-feasible cases.

   The MILP is undecided. This note did not check the other entries of that list.
5. G1, G2 and G3 of note 29 hold on all 3,132 classes (`kempty_classes.log`). For a single star they follow from MUFPF and the definition of blocks. A K edge has no links, an A edge has only ν-links, and a B edge has only μ-links. That gives G1 and G2. For G3, μ maps the points of a block to themselves and maps each O edge to itself. If only one edge of the block is not in O, μ maps it to itself, so μ is twin on it, a contradiction. The same argument with ν covers the non-in edges. At star level the three laws remove nothing. Only the pattern law and N ≥ 0 remove classes.
6. The route audit of 2026-11-04 is a session record, not a note. It found that a SAT star split at an isolated line had already run on omarchy, in `~/conway_kit/z2_kempty_stars_20261027`. That run used the 3,132 K = ∅ classes on the even-quotient CNF at 300 s each. 2,048 classes ran, and all ended TIMEOUT. No note records it, and its state is EXPLORED. This note did not re-inspect it, because prompt §0 forbids ssh to omarchy.

## 9. A fifth lead (proposal, not started)

Lead 2.5: decide C3b at κ_e = 0 in its design form.

For x ∈ P put H_x = {v ∈ W : x ∈ Φ(v)}. The edges of H_x are W-pairs, so H_x is a subgraph of the cocktail-party graph K₁₂ − I, where I is the matching of the six twin pairs. C3b at one line is then equivalent to the existence of 12 subgraphs H_x of K₁₂ − I with
- D1: every edge of K₁₂ − I lies in exactly two H_x;
- D2: |H_x ∩ H_y| = 1 − [y = μx] for x ≠ y;
- D3: deg_{H_x}(z) = R(z,x), the right-hand side of (B);
- D4: |H_x ∩ τH_z| = N(x,z).

Put Φ(v) = {x : v ∈ H_x}. By D1, Φ(v) has two elements. By D2, Φ(v) is never a μ-pair, and each non-μ-pair {x, y} occurs exactly once. So D1 and D2 make Φ a bijection onto S. D1 and D2 describe a variant of an orthogonal double cover of K₁₂ − I. Every edge lies on two pages, and two pages share exactly one edge, except the six μ-pairs of pages, which share none. D3 fixes the degree sequence of each page, which has 10 edges, and D4 is the twist by τ. Orthogonal double covers are a studied class of designs. No literature result was checked for this case, which has prescribed page degrees and a twist.

Where κ_e = 0 would enter. R(·,x) is 2 at every point, minus one unit at each of x, x′, μx and (νx)′. The page types follow:

| x lies on | Points that lose a unit | Shape of H_x |
|---|---|---|
| a K edge (μx = νx = x′) | x and x′, twice each | x, x′ isolated, cycles on the other 10 points |
| an A edge | x′ twice, and x, (νx)′ | x′ isolated, one path plus cycles |
| a B edge | x twice, and x′, μx | x isolated, one path plus cycles |
| a Z edge | x, x′, μx, (νx)′ | two paths plus cycles; if μx = (νx)′, μx isolated and one path plus cycles |

So at κ_e = 0 every page has a path component, while at κ_e ≥ 1 the pages of the K points have none. The controls agree. On every control line, `rmatrix_m1.log` and `rmatrix_m2.log` count exactly 2κ_e pages without a path, and every other page has two paths.

Method. Search page by page. Choose H_0, H_1, … in turn among the subgraphs of K₁₂ − I with degree sequence R(·,x). Prune with D1, edge multiplicity at most 2, and with D2 as soon as two pages are fixed. Apply D4 once H_x and H_z are both fixed. This branches on whole pages, where `phi_search.py` branches on orbit options; whether it prunes better is unknown. Every "no Φ" verdict needs a second, independent order. The positive control for the code is a Γ₃ or Γ₄ line, where the cache Φ is a solution.

Risks under §5:
- Step 3. C3a is a relaxation of C3b, and it is satisfiable on eight K = ∅ classes. So C3b may well be satisfiable at κ_e = 0 too, and a refutation has to use the page types. If the search refuted C3b for every m = 7 star, isolated or not, it would give hZ2 without the ten certificates. A result that strong would need an independent check before anyone relies on it.
- Scope. The decision has to cover the 2,848 law-passing K = ∅ classes. A verdict of an exact search is EXPLORED. PROVED would need a certificate, for example a DRAT proof for a CNF encoding. Prompt 41 §0 forbids running a SAT solver, so that step needs Antonio's decision. It would also need a Lean bridge from the star class to the residual.
- Cost. The omarchy run of §8 item 6 timed out on the whole even-quotient CNF for each class. C3b is a much smaller system at one anchor, but the 60 s probes of §5 did not decide it either.

## 10. Status

| Item | State | Evidence |
|---|---|---|
| Statement IL | **PENDING** | this note |
| hZ2 | **PENDING** | |
| r00–r07, each | **PENDING** | §7 |
| `Z2Q0Deg3.noKDeg3` | **PROVED** (choice-free) as recorded; not re-checked here | `Conway/Z2Q0Deg3.lean:640` |
| r08–r28 | **PROVED** at CNF scope as recorded; not re-checked here | note 31 |
| F1–F3, LL1, Cells, LL2, GT1, GT2, GT4, GT5, N0–N4, (B), P1–P5 | **EXPLORED**: derived by hand, screened on 363 involutions by two methods with 0 failures, not formalized | §2–§6 |
| σ on classes 7, 9, 21, 23, 24, 26, 28, 32 | **EXPLORED**: found, then re-verified by recomputation | `sigma_probe*.jsonl` |
| C3b on classes 7, 9, 21, 32 | **EXPLORED**: undecided at 60 s each | `phi_probe.jsonl` |
| C4 bookkeeping on r00–r07 | **EXPLORED**: satisfiable, two methods | `scope_pairing.log` |
| Scripts in `scripts/z2_isolated_line/` | **EXPLORED**: exploratory tools with no unit tests | |
| Lean | none written | prompt 41 §6 |

Scripts, by candidate:
- C1: `farline_screen.py`.
- C2: `grids_screen.py`, `grids_u4_stats.py`.
- C3a: `nmatrix_screen.py`, `kempty_classes.py`, `sigma_search.py`.
- C3b: `rmatrix_screen.py`, `phi_search.py`, `phi_anneal.py`.
- C4: `partner_screen.py`, `scope_pairing.py`.
- All candidates: `compare_methods.py`.
