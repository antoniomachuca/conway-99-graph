# Mandatory Project Rules: Scientific Honesty and Communication

This file defines the permanent behavioral and communication directives for all agents, subagents, and models interacting with this repository.

## Personal planning board (Kanvas)

`kanvas.json` at the repo root is Antonio's private idea board. It is gitignored, as are `.agents/skills/kanvas/` and `.claude/skills/kanvas/`. It is not a record of mathematical status. Sections 2 and 3 remain the only status rules. A card's state is not PROVED, COMPUTATIONALLY VERIFIED, COMPILED, EXPLORED, or PENDING.

Use the board only when Antonio asks. Then follow `.agents/skills/kanvas/SKILL.md` and change the board only through `python3 .agents/skills/kanvas/kanvas.py`. Do not edit `kanvas.json` by hand. Do not run the skill's session protocol on your own.

---

## 1. Radical Honesty and Epistemological Rigor (Anti-AI-Slop)
- **Always speak honestly, soberly, realistically, and directly.**
- All forms of "AI-hype", artificial complacency, unjustified optimism, and grandiose claims ("Grand Theorem Proven", "100% Solved", "Ready for Publication", "Definitive Breakthrough") are strictly forbidden.
- Communication must adopt the austere and precise tone of a skeptical mathematician or forensic auditor.

---

## 2. Strict Five-State Taxonomy
Every reported result must be explicitly categorized into one of these five operational states:
1. **PROVED:**
   - In Lean 4: Requires 0 `sorry`, 0 `sorryAx`, no project-specific `axiom` declarations, and `#print axioms` showing a subset of the standard Lean/Mathlib foundation `[propext, Classical.choice, Quot.sound]`.
   - Every reported Lean result must state its exact axiom set, so choice-free results stay distinguishable: write **PROVED (choice-free)** for a subset of `[propext, Quot.sound]` and **PROVED (classical)** when `Classical.choice` appears. Record the set in the docstring or status table next to the theorem, and keep the `#print axioms` line in the file.
   - Policy amended 2026-10-16 at the user's request. Before that date, PROVED meant choice-free only; every result recorded as PROVED before the amendment is choice-free.
   - In SAT: Requires that the solver log explicitly terminates in `s UNSATISFIABLE` or `s SATISFIABLE`, and the DRAT proof is verified with `drat-trim` returning `s VERIFIED`.
2. **COMPUTATIONALLY VERIFIED:**
   - Policy amended 2026-11-20 at the user's request to recognize the classical peer-reviewed computer-assisted proof standard (*Mathematics of Computation* / *Journal of Combinatorial Designs*), while keeping formal **PROVED** (Lean/DRAT) strictly distinct.
   - Requires **all five** of the following criteria (if any single criterion is missing, the result remains **EXPLORED**):
     1. *Rigorous arithmetic with no uncertified floating-point heuristics:* exact arbitrary-precision / integer arithmetic (e.g., GMP, exact Bareiss) or outward-rounded IEEE-754 interval arithmetic with verified runtime environment (`-ffp-contract=off`, `-fno-fast-math`, runtime rounding-mode check).
     2. *Two completely independent implementations:* zero shared search code and distinct algorithmic formulations matching exhaustively across the entire search space (exact per-case / per-block agreement).
     3. *Audited mathematical reduction and independent instance generation from the formal definition:* every pruning rule and symmetry cut (`Stab(K)`, `d0`, etc.) has a proved mathematical derivation (in Lean or auditable proof), and all input catalogs/instances are independently regenerated from the original graph/quotient definition (`ConwayAdj` / `QuotientSystem`) with zero shared generator code and verified to match completely (eliminating shared-specification bugs).
     4. *Positive and negative controls covering all active rules:* verified against known positive solutions and fault-injection negative controls; any active rule without a natural positive instance at the target parameter must be formally proved in Lean (and/or exercised on verified synthetic positive controls).
     5. *Complete reproducibility on disk:* archived source code, compiler flags, input files, full execution logs, and SHA-256 manifests audited against disk.
   - Never label a **COMPUTATIONALLY VERIFIED** result as formal **PROVED**.
3. **COMPILED:**
   - Code that compiles cleanly with `lake build` or standard compiler, but whose theorems contain `sorry`, transitively depend on `sorryAx`, or assume premises not formally certified in the kernel.
   - Production Python SAT compilers whose canonical symmetry cuts and constraint encodings pass deterministic unit test suites (`tests/test_canonical_sat_compilers.py`).
4. **EXPLORED:**
   - SAT searches that have not reached a conclusion (interrupted by timeout/SIGTERM or currently running), Python/SMT (Z3) scripts without certified resolution proofs, or exhaustive computational searches that do not satisfy all five criteria of **COMPUTATIONALLY VERIFIED** (e.g., single implementation, floating-point heuristics, or unverified/shared instance generators).
5. **PENDING:**
   - Open mathematical hypotheses, unresolved instances, or pending lemmas.

---

## 3. Forensic Anti-Hallucination Protocol
- If a prior claim or report does not match the actual state of files on disk, state explicitly:
  > **‘The claim is false according to the current state of the repository.’**
- It is strictly forbidden to assume a `.drat` file is complete merely because it exists.
- It is strictly forbidden to claim a process executed if there is no verifiable evidence in the logs.
- It is strictly forbidden to confuse a conditional proof (with added premises inside the formula) with an unconditional mathematical demonstration.

---

## 4. Real-World Context of Conway's 99-Graph
- Always remember that Conway's 99-graph is an open mathematical problem unsolved for over 50 years.
- If the graph exists, the prevailing consensus in the literature is that it is rigid ($\mathrm{Aut}(G) = \{1\}$).
- Searches under symmetry groups ($\mathbb{Z}_2, \mathbb{Z}_3, \mathbb{Z}_7$) only cover specific branches with automorphisms; if the graph lacks symmetries, these searches will never find it.

## 4b. Cube-and-conquer (Conway/CnfCube.lean)

`ConwayCNF.unsat_of_cubes` (PROVED, choice-free): for a decision tree `T` with positive split
variables (`T.wf`), refuting every `F ++ units p`, p ∈ `T.cubes`, refutes `F`.
`scripts/cubes_to_lean.py` turns a march_cu cube file into a Lean `CubeTree` module. Branches that
the cuber refuted itself become explicit leaf cubes, which must also be refuted with DRAT.
`CubeTree.cubesText` writes the cubes for rebuilding each cube CNF as base CNF + units. This is
for single instances that a plain CDCL run cannot finish (12 h triage timeouts of 2026-10-18).
march_cu (built on omarchy at ~/conway_kit/tools/CnC/march_cu, microsat patched to
`mem_max = 300000000`, `-std=gnu99 -fcommon`) did not finish its root lookahead on Z2_c2_s2, raw
(963144 vars) or after CaDiCaL `-P3` simplification (217473 free vars), within 5-30 min; it is
not usable at this size.  `Conway/Z2Cube.lean` instead splits on the partner orbit of further
far vertices (AND variables a(y, k, flip84 y)); bridges `z2_c2_s2_of_cubes1/2` PROVED
(choice-free).  Timing sample: ~/conway_kit/z2cube_20261018 (provenance.txt, status.log).

## 5. Verification Notes for Lean 4.33.1
- The `by_cases` macro opens `Classical`. `Classical.choice` is accepted (see Section 2), but a proof that depends on it must be labelled PROVED (classical). Prefer constructive case splits where they cost nothing, and always inspect the final theorem's transitive axioms.
- Library simplification lemmas can introduce `Classical.choice` even when the source contains no explicit classical command. This was observed for `Int.natCast_eq_zero`; use the axiom output, not a source-text scan, to record the axiom set. `grind` also introduces `Classical.choice` (observed 2026-10-16). `omega` closing a goal like `0 = ys.length + 1` obtained by `rw … at` also pulled `Classical.choice` (Conway/Z11Relabel.lean, `sorted_insDesc`); `Nat.succ_ne_zero` avoids it. A kernel-checked search over 9x9 orbit matrices (`decide +kernel`) was measured infeasible: certifying the candidate-row domains did not finish (details in Conway/Z11Relabel.lean history). (2026-11-24) It became feasible once split into 8809 modules, one `decide +kernel` leaf or one rewrite step per state (§7, order 11 paragraph).
- Targeted checks for the root coverage and root-26 bridge are `lake build Conway.Z7RootCoverage Conway.Z7Root26Bridge`, followed by `lake env lean -M1536 -j1 Conway/Z7RootCoverage.lean` and the analogous command for `Conway/Z7Root26Bridge.lean`. Coverage does not certify all root refutations, and a root-specific bridge does not certify the entire Python encoder.
- For Z7 row-norm work, verify `lake build Conway.Z7Root22Arithmetic Conway.TestZ7RootNorm`. Keep closed finite arithmetic certificate checks kernel-based (`decide +kernel`). If `omega` treats `Fin` projections and their Nat values as unrelated atoms, expose a Nat-typed lemma before changing resource limits or mathematical constraints.
- Parity checks: `lake build Conway.Z7ComplementParity Conway.TestZ7RootParity Conway.TestZ7ComplementParity`. Write bang lookups as `xs[i]! = ...` with a space; `xs[i]!=...` parses as Boolean inequality, not a bang lookup followed by equality.
- Z7 closure: `Conway/Z7FinalClosure.lean` proves `conway_no_z7_automorphism_kernel` from the 33 root exclusions. `Z7Main.conway_no_z7_automorphism` is now the kernel theorem derived from it. Audit with `lake build Conway.Z7FinalClosure` and `#print axioms Matrix99.conway_no_z7_automorphism_kernel`.
- Kernel memory: measure physical footprint (`proc_pid_rusage` `ri_phys_footprint`, as in `scratch/lead_bounded_long_20261011.py`), not `ps` RSS; RSS hid 20 GB of compressed and swapped memory. Kernel caches are per declaration, so split large `decide +kernel` checks into many theorems: `z7UnaryRows_cached_i` (depth-4 generator split), the chunked per-root Search template (`scripts/z7_search_template.py`), and the five `cauchyCheck_ok_a` lemmas. Avoid `DecidableEq`/`BEq` instances on large `List (List Nat)`; use explicit Bool comparators with soundness lemmas. Long `rw` chains over goals containing large literals grow quadratically; assemble in groups of at most 16.
- Build heavy modules one target per `lake build`; multi-target builds run several Lean processes in parallel and exceed the memory cap.
- Mathlib coexists with `Conway.*` only since 2026-10-21: `Conway/Matrix.lean` used to declare `Function.Bijective` and a root `f^[n]` notation, both of which clash with Mathlib. They are now `Function.CBijective` and the notation named `conwayIterNotation`. Mathlib-based modules live in the `ConwayLattice/` subproject (it requires `conway` at `..`). Inside a file that imports both, `f^[n]` is ambiguous with Mathlib's `Nat.iterate` notation; avoid writing it there.
- `scripts/run_lean_root_closer.py` exits immediately while `scratch/closer.pause` exists. Another agent on this machine has restarted the closer before.
- A single `decide +kernel` over `∀ i s1 s2 s3 : Fin 7` with `List.find?`-based maps exceeded 2 GiB (killed at 2,053 MiB after 22.5 s; Conway/Z2Q0Deg3.lean, docs/hz2_paths/14_q0_kind2_saturation.md §3). One edge at a time costs about 215 MiB above the import baseline. Within one file the footprint grows with the number of such declarations: two of them peaked at 704 MiB. The two-stage relabelling (`swapE`, then `pperm`) needs one check over 216 tuples, and the whole file peaks near 0.5 GiB.
- `etr 0 i i = 0` for a variable `i` is not closed by `unfold etr; split <;> rfl`. The kernel-checked `etr_snd : ∀ x y, etr x y y = x` closes it.

---

## 6. Z84 second-subconstituent reduction (feat/conway84-subconstituent)

`Conway/Z84Subconstituent.lean` proves `Matrix99.second_subconstituent_reduction`
(a *conditional* structural reduction, not a proof the 99-graph exists).

Verification commands used (all Lean runs under the 300 s / 2 GiB wrapper
`scratch/lead_bounded_20261007.py` with scratch stem dir `scratch/z84_block_20261011/`):

```bash
python3 -I -B scratch/lead_bounded_20261007.py scratch/z84_block_20261011/<stem> \
  /bin/sh -c 'cd "$1" && shift && exec "$@"' sh "<worktree>" \
  lake build Conway.Z84Subconstituent Conway.TestZ84Subconstituent
python3 -I -B scratch/lead_bounded_20261007.py scratch/z84_block_20261011/<stem> \
  /bin/sh -c 'cd "$1" && shift && exec "$@"' sh "<worktree>" \
  lake env lean Conway/Z84Subconstituent.lean
python3 -I -B scratch/lead_bounded_20261007.py scratch/z84_block_20261011/<stem> \
  /bin/sh -c 'cd "$1" && shift && exec "$@"' sh "<worktree>" \
  lake env lean Conway/TestZ84Subconstituent.lean
python3 -m pytest tests/test_z84_constants.py -q
```

Status: all `#print axioms` outputs for the six theorems are a subset of
`[propext, Quot.sound]` (no `sorryAx`, no `Classical.choice`). Note: on `Nat`,
`beq_self_eq_true n` pulls in `Classical.choice` (through the instance it is
applied at; the constant alone is axiom-free), while `beq_iff_eq.mpr rfl` is clean.
This tainted `targetRHS_diag` and `conway_vertex_degree` on `main`; it is fixed on
this branch. Kernel `decide` must not range over `∀ x : Fin n` with `B_val`/`K_val`
in the body (indexed `getElem!` exhausts 2 GiB); check the arrays against the
structural generators `genM`/`genB`/`genK` in one pass instead.

`Conway/Z84Relabel.lean` proves `conway_relabel_block`, `conway_exists_iff_block` and
`conway_exists_iff_residual` (every Conway adjacency matrix is a relabelling of some
`block_A X`). Check with `lake build Conway.Z84Relabel Conway.TestZ84Subconstituent` and
`lake env lean Conway/Z84Relabel.lean`. In Lean 4.33.1 the core lemmas
`List.perm_ext_iff_of_nodup`, `List.mem_erase_of_ne` and `List.length_erase_of_mem` depend
on `Classical.choice`; the module uses its own choice-free replacements.

---

## 7. Conditional automorphism classification (GrandClassification)

`Conway/GrandClassification.lean` proves
`Matrix99.conway_aut_trivial_of_hypotheses` — every automorphism of a Conway
adjacency matrix is the identity — conditional on five explicitly named
hypotheses hZ2, hP11, hF3, hT6, hT27 (status: COMPILED, conditional reduction;
axioms [propext, Quot.sound]):

(2026-10-21) The fixed-point-free order-3 branch no longer needs hT6 or hT27.
`Matrix99.conway_no_z3_fpf` (ConwayLattice/Bridge.lean, Mathlib subproject) is PROVED
(classical), axioms [propext, Classical.choice, Quot.sound]. It formalizes the discriminant
obstruction (Djematene, Zenodo 10.5281/zenodo.23305123, not refereed): ConwayLattice/Discriminant.lean
`no_QMData`, via ℤ[ω] (ConwayLattice/Eisenstein.lean) and saturated kernel bases over a PID
(ConwayLattice/SatKernel.lean). `conway_aut_trivial_of_hypotheses_disc` and `noZ3FpfT6_holds`
(ConwayLattice/GrandClassificationDisc.lean) state the classification with hZ2, hP11, hF3 only.
Plan and verification commands: docs/hT6_discriminant_route.md. Items 5 and 6 below are history.

(2026-10-21) hF3 is no longer needed either. `Matrix99.conway_no_z3_fixed3`
(ConwayLattice/Fixed3Bridge.lean) is PROVED (classical), axioms [propext, Classical.choice,
Quot.sound]: no automorphism of order 3 with exactly three fixed points. It formalizes the
weighted discriminant obstruction of the same preprint (section on three fixed points):
ConwayLattice/Fixed3Disc.lean `Fx3.no_Fx3Data` (index Fin 32 ⊕ Fin 3, weights 3 and 1), with the
bridge from `enumerateZ3Fixed3Orbits` through the bijection Fin 3 ⊕ (Fin 32 × Fin 3) ≃ Fin 99
(`F3Ctx.Φ_bij`). That the fixed points form a triangle is derived from the equations (`F3Ctx.Fm_eq`).
`conway_aut_trivial_of_hZ2_hP11` (ConwayLattice/GrandClassificationDisc.lean) states the
classification with hZ2 and hP11 only. Item 3 below is history.

(2026-11-24) hP11 is no longer needed. `Matrix99.no_rowZeroSorted` (no row-0-sorted
`Z11OrbitMatrix`) and `conway_literature_bounds_kernel` (`ConwayLiteratureBounds` without hP11)
are PROVED (choice-free), axioms [propext, Quot.sound]. `Matrix99.conway_aut_trivial_of_hZ2`
(ConwayLattice/GrandClassificationOrder11.lean) is PROVED (classical), axioms [propext,
Classical.choice, Quot.sound]: the classification with hZ2 only, same conclusion as
`conway_aut_trivial_of_hZ2_hP11`. Certificate: the search `Z11Kernel.search` over 9x9 orbit
matrices (Conway/Z11Kernel.lean: base-6 row codes, row sums 14, B² + B = 12I + 22J, diagonal in
{0, 2, 4}, entries ≤ 5, row 0 non-increasing on columns 1..8); bridge `Z11Kernel.search_hits`
(Conway/Z11KernelHit.lean: every row-0-sorted matrix is returned by the search, from
`entry_le_five`, `diag_cases` and `RowZeroSorted`), [propext, Quot.sound]; emptiness
`Z11Kernel.empty_0` (Conway/Z11Kernel/E0.lean), [propext], assembled from 8809 generated modules
under Conway/Z11Kernel/ (6309 `decide +kernel` leaves of at most 2000 search nodes, 2169 branch
and 331 row-completion rewrite steps; 26,492 theorems, no defs). Positive control
`Z11Kernel.row0_enum` (Conway/Z11KernelRow0.lean): the same search stopped after row 0 returns
the 7 sorted row-0 codes, [propext]. Generator: scripts/gen_z11_kernel.py (regenerated
2026-11-24 into a scratch dir: byte-identical to Conway/Z11Kernel/; it also writes the build
order). An independent Python enumeration from the `Z11OrbitMatrix` fields (entries ≤ 11, no
shared code) finds the same 7 row-0 codes and 0 matrices (EXPLORED, cross-check only). Build:
the certificate one `lake build Conway.Z11Kernel.<M>` per module in build order (children first;
under 2 h on the Mac on 2026-11-23, scratch/z11_kernel_20261123/build_all.log), then
`lake build ConwayLattice.GrandClassificationOrder11` inside ConwayLattice/ (2.4 h on the Mac on
2026-11-23, most of it the stale Z7 chain). Lake rebuilds stale independent Z7 modules in
parallel even for one target; such a rebuild thrashed the 16 GB Mac on 2026-11-23. With stale Z7
oleans, rebuild the Z7 roots one at a time first (§5). A file importing
ConwayLattice.GrandClassificationOrder11 reaches 3.7 GB maximum RSS (`/usr/bin/time -l`), so the
2 GiB `ps`-RSS wrapper stops `lake env lean` on it; the 2026-11-24 audit ran it unwrapped at nice 10.
The CNF/DRAT certificate of item 1 stays as independent evidence; the hP11 text there is history.

1. (removed 2026-10-16) `hLit`.  Every clause of `ConwayLiteratureBounds` is
   now the theorem `conway_literature_bounds` (given hP11), PROVED
   (choice-free): `involution_fixed` by `InvolutionFixed.conway_involution_fixed`
   (Makhnev–Minakova 2004 Thm 1(1)), `order3_fixed` by
   `Order3Fixed.conway_order3_fixed`, `prime_order` from
   `PrimeOrbits.prime_order_cases` (p ∈ {2,3,5,7,11}), `NoOrder5.conway_no_order5`,
   `PrimeOrbits.order11_fpf` and hP11.  `CharInt.char_integrality`
   (α₁ + 4α₀ ≡ 4 mod 7) is PROVED (choice-free).  Sources:
   docs/hLit_source_audit.md (p = 11 is excluded in the literature only by
   the Behbahani–Lam computer search).
   (superseded 2026-11-24 by `no_rowZeroSorted`, see above; history) `hP11 : Z11CnfUnsat` —
   the Lean-exported 9x9 orbit-matrix CNF `cnfZ11`
   (`lake exe z11cnf`); bridge `no_order11_fpf_of_cnf` PROVED (choice-free);
   refutation PROVED at CNF scope: CaDiCaL 1.9.5 and Kissat 4.0.4 both
   `s UNSATISFIABLE`, both DRAT proofs `s VERIFIED` by drat-trim
   (proofs/z11_order11/).
2. `hZ2 : NoInvolutionOneFixed` — no involution with exactly one fixed point.
   COMPUTATIONALLY VERIFIED since 2026-12-10 (`NoKEdge` + `r00`, see the note 85 paragraph
   below); not PROVED.  With `conway_involution_fixed` this is equivalent to "no
   involution at all".  Block form PROVED (choice-free) in Conway/Z2Block.lean:
   `alpha1_eq_14` (x ~ t x iff x ~ a), `t_swaps` (t swaps each matching edge of
   N(a)), `t_comm` (in any block labelling rooted at a, t = σ ∘ tau0 ∘ σ⁻¹ for
   the fixed permutation `tau0`: twin on N(a), `flip84` on the 84 pairs),
   `involution_block`, and `noInvolutionOneFixed_iff_block` in
   GrandClassification: hZ2 ⟺ no `flip84`-invariant residual X with
   `ConwayAdj (block_A X)`.  Building it required renaming three list lemmas of
   Conway/Z84Relabel.lean (`beq_mem_erase_of_ne`, `beq_length_erase_mem`,
   `beq_nodup_sub_length_le`): they clashed with Conway/CauchyReduction.lean, so
   the root module Conway.lean, which imports both, failed with a duplicate
   declaration before 2026-10-17.  Conway/Z2Partner.lean (PROVED, choice-free):
   `X_self_flip`, `partner` (the common neighbours of y and flip84 y are one
   flip84-orbit {z, flip84 z}: the 42 orbits are paired).  Hand analysis,
   reduction to a 42-vertex signed quotient and positive controls (Paley(9),
   BvLS(243): no contradiction can come from λ = 1, μ = 2 identities alone):
   docs/hZ2_block_analysis.md, scripts/z2_bvls_positive_control.py.
   Three-case split PROVED (choice-free) in Conway/Z2Cases.lean:
   `relabel` (matching-preserving relabellings keep flip-invariant Conway
   residuals), `three_cases`, `noInvolution_iff_three_cases`
   (= `noInvolutionOneFixed_iff_three_cases` in GrandClassification): hZ2 iff
   none of the normalized partner configurations {0,3}, {0,4}, {4,6} of the far
   vertex {0,2} admits a residual.  The 84 normalizing permutations are data
   checked by `decide +kernel` (`z_check`).  No case is refuted.
   CNF route (Conway/Z2CNF.lean, PROVED choice-free as an implication):
   `cnfZ2 n` for n ∈ {cn2, cn1, cn0} (`lake exe z2cnf`: Z2_case2/1/0.cnf, 963144 vars,
   1897814 clauses), `cnfZ2_sound`, `noInvolution_of_cnf`,
   `GrandClassification.noInvolutionOneFixed_of_cnf : Z2CnfUnsat → NoInvolutionOneFixed`.
   Refutations PENDING: runs started 2026-10-17 16:30 on omarchy under
   ~/conway_kit/z2_lean_20261017 (CaDiCaL + DRAT + drat-trim, 3 in parallel, 48 h,
   nice 10; sha256 checked against the Lean export).  The two exploratory nf_cuts runs
   (no DRAT) were stopped to free the cores.
   Second level (Conway/Z2Cases2.lean, PROVED choice-free): `level2` fixes a second far vertex
   y1_t per case and normalizes its partner orbit with kernel-checked tables (`l2_check2/1/0`),
   giving 23 subcases (7 + 9 + 7; 6 of them put the partner on the orbit of y0 or cn_t and are
   refuted by the μ-count); `cnfZ2b_sound`, `noInvolution_of_cnf2`; exporter `lake exe z2cnf2`
   (Z2_c{t}_s{s}.cnf).
   Conway/Z2PartnerStructure.lean (2026-10-18): `pairAt_symm`, `pairAt_unique`,
   `pairAt_no_reuse`, and `elementary_subcase_excluded` are PROVED (choice-free),
   axioms [propext, Quot.sound]. The six elementary graph configurations are now
   excluded directly in the kernel, independently of their external CNF certificates.
   `remainingSubcases_length` is PROVED (choice-free), axioms [propext]: 17 cases remain.
   `noInvolution_of_cnf17` and `GrandClassification.noInvolutionOneFixed_of_cnf17`
   are PROVED (choice-free) as implications, axioms [propext, Quot.sound], from
   refutations of these 17 CNFs. They do not assert those refutations or hZ2.
   Conway/Z2Quotient.lean (2026-10-18): the 42-orbit quotient of a flip84-invariant residual.
   `quotient_U`, `quotient_Ue` (even quotient Q), `quotient_S`, `quotient_So` (odd, signed
   quotient), `quotient_forward` and `noInvolution_of_noQuotient` (hZ2 from the nonexistence
   of a `QuotientSystem Q S`) are PROVED (choice-free), axioms [propext, Quot.sound].  No
   refutation of `QuotientSystem` exists.  Conway/Z2TwinQuotient.lean (`no_twinQ`,
   `no_twin_residual`, same axioms) is an independent proof of the all-twin obstruction.
   Conway/Z2NoTwin.lean (2026-10-18): `noTwin` (no flip84-invariant Conway residual is twin,
   i.e. has every partner orbit equal to the twin orbit; argument in the even quotient, uses
   k = 14) and `noInvolution_iff_case10` (hZ2 iff cases 1 and 0 of
   `noInvolution_iff_three_cases` admit no residual) are PROVED (choice-free), axioms
   [propext, Quot.sound].  Case 2 (all 7 second-level subcases, including the three 12 h
   timeouts c2_s2, c2_s6, c2_s45) is not needed for hZ2.
   Conway/Z2TwinBridge.lean: `remainingSubcases10_length` (PROVED (choice-free), [propext]):
   12 case-1/case-0 subcases remain, the 16 of cases 1 and 0 minus the 4 partner-reuse
   exclusions c1_s0, c1_s2, c0_s0, c0_s44.  `noInvolution_of_cnf12` and
   `GrandClassification.noInvolutionOneFixed_of_cnf12` (hZ2 from refutations of these 12
   CNFs) and the older `noInvolution_of_cnf13` (the 12 CNFs and the all-twin CNF `cnfZ2T`)
   are PROVED (choice-free) as implications, axioms [propext, Quot.sound].  The 12
   refutations are PENDING: Z2_c1_s{3,4,24,25,26,44,60} and Z2_c0_s{2,6,45,46,72}.  None
   has a certificate; the six certified level-2 CNFs are the six kernel-excluded ones.
   Conway/Z2Cubes12.lean (2026-10-19, branch feat/hz2-cube-and-conquer): `Cube.treeFor c`
   splits each of the 12 CNFs on the partner orbit of a third far vertex
   y2 = head of `freeReps [cy0, n, y1, s]` (37 positive cubes + 1 all-negative cube, 456 in
   all).  `treeFor_wf`, the 12 `z2_*_of_cubes` and `noInvolution_of_cubes12` (hZ2 from the
   456 cube refutations) are PROVED (choice-free), axioms [propext, Quot.sound]; the 12
   `tree_*_wf`: [propext].  Exporter `lake exe z2cubes12` (Z2Cubes12Txt.lean); the 456 cube
   literal lists used on omarchy equal the Lean `treeFor` cubes (checked by `#eval`).
   Cube 37 of each subcase (partner of y2 on a used orbit): PROVED at CNF scope, CaDiCaL
   `s UNSATISFIABLE` with 0 conflicts, drat-trim `s VERIFIED` (core 361-580 clauses), on the
   Mac and again on omarchy with byte-identical DRAT (proofs/z2_cubes12/).  The 444
   positive cubes: PENDING.  Proof-free 600 s triage under ~/conway_kit/z2_cubes12 (pass 2,
   started 2026-10-19 18:46): the first 300 all ended `s UNKNOWN`.  The same split on
   c2_s2 (z2cube_20261018: one tree1 cube and five positive tree2 cubes, 3 h each) also
   ended `s UNKNOWN`, so one or two partner-orbit splits have not made these CNFs easy
   for CaDiCaL.  Final pass-2 state (worker_status_pos.json): 310 positive leaves timed out
   at 600 s and 134 were unattempted when the worker pool was stopped (2026-10-20 00:00).
   Conway/Z2CubesLevel3.lean (2026-10-20): `treeLevel3 c` = `tree2 (Uc c) y2 y3`, with
   y3 = head of `freeReps (y2 :: Uc c)`; 1298 cubes per subcase, 15576 in all.
   `treeLevel3_c*_wf`, `treeLevel3_wf`: PROVED (choice-free), axioms [propext].
   `noInvolution_of_cubes_level3` (hZ2 from the 15576 cube refutations): PROVED
   (choice-free) as an implication, axioms [propext, Quot.sound].  Exporter
   `lake exe z2cubes3` (Z2Cubes3Txt.lean); scripts/export_z2_cubes_level3.py output is
   byte-identical to it for all 12 subcases.  Cube 1297 of each subcase equals level-2
   cube 37 (certified above).  The other 15564 cubes: PENDING, no solver run.  First batch
   planned: the 432 cubes with cube_id = 36 j, j = 1..36 (partner of y2 fixed, every
   candidate partner of y3 false).  `Z2_c0_s2` and `Z2_c1_s44` have identical cube files
   but different base CNFs.
   Conway/Z2Cases3.lean, Conway/Z2Cases3Reuse.lean (2026-10-18): third-level normal form of
   c2_s2, c2_s6, c2_s45 (`level3`, 13 + 13 + 6 = 32 children, `subcases3_length`), seven
   reused-partner children excluded in the kernel (`subcases3r_length`: 25 remain),
   `noInvolution_of_cnf14_25` (14 second-level and 25 third-level CNFs; exporter
   `lake exe z2cnf3`), PROVED (choice-free) as implications, axioms [propext, Quot.sound].
   After `noTwin` this route is an alternative, not a requirement.
   Lean lesson: `(a, L).2 = L` by `rfl` hit max recursion when L
   contains `List.filter … (List.finRange 84)` with `B_val` (the unifier unfolds L before
   reducing the projection); prove such lemmas by `unfold f; dsimp only`.
   Conway/Z2TwoTwin.lean, Conway/Z2NoTwinEdge.lean (2026-10-22/23): `Z2TwoTwin.noTwoTwin`
   (no two quotient-twin edges) and Theorem P, `Z2NoTwinEdge.noTwinEdge` (no edge i with all
   six edge-pairs through i of kind 2; docs/hz2_paths/11_sparse_cubes.md §1, formalization
   notes in docs/hz2_paths/12_theoremP_lean.md), PROVED (choice-free), axioms
   [propext, Quot.sound].  The only k = 14 input is `Z2TwoTwin.sB_oneG` (Step 4); Step 7 is
   the kernel table `par_data`.  `noInvolution_iff_q0` (hZ2 iff no residual has all seven
   edges non-twin), same axioms, is a reduction: case q0 is PENDING.  Theorem P refutes no
   CNF; the even-quotient cube CNFs of docs/hz2_paths/10_twin_count.md are Python encodings
   (EXPLORED).  Conway/Z2Q0Deg3.lean (2026-10-23): S1, `Z2Q0Deg3.sB_oneK` (a single kind-2
   edge-pair c gives every orbit over an edge-pair disjoint from c exactly one neighbour orbit
   over c; row sums 2·(12−2) = 20 = 2·C(5,2), the only k = 14 input), Theorem P′,
   `Z2Q0Deg3.noKDeg3` (no edge with three distinct kind-2 edge-pairs), and
   `noInvolution_iff_kdeg2` (hZ2 iff no residual whose kind-2 graph has maximum degree ≤ 2),
   PROVED (choice-free), axioms [propext, Quot.sound]; docs/hz2_paths/14_q0_kind2_saturation.md.
   Of the 20 open q0 cubes, 901, 958, 993, 994, 998, 999, 1005 and 1006 are no longer needed
   for hZ2 (their CNFs are not refuted); 29 types of K remain, 12 of them open cubes (0, 278,
   897, 899, 951, 985, 989, 1002, 1004, 1007, 1008, 1009). That case is PENDING.
   Cube 989 (K = P5, 2026-10-25): its even-quotient CNF `kc_0989_redo.cnf` (sha256
   feb6f80cd2947f5b69ac25178686c1ba2dc5e2e7d1b673aebaf0e63172d1bbc1) is refuted, PROVED at
   CNF scope: CaDiCaL 2.1.3 `s UNSATISFIABLE` (rc 20, 13 h 50 min) and drat-trim `s VERIFIED`
   (binary DRAT, 18,649,519,051 bytes, 33,610 s), on omarchy under
   ~/conway_kit/z2_twincount_20261022/redo.  `kc_0989.drat.zst` (sha256
   e2e7748df6bbcce3b9c1d488dba134dfe8db23761a3ef70fc2e47da602456102) is uploaded to Zenodo
   deposition 23571481, not public on 2026-10-26.  The CNF is a Python encoding with no Lean
   bridge, so this does not discharge hZ2.
   Conway/Z2Quotient{Even,Mate,Mod7,Spectrum}.lean: eigenvectors of Mq, partner
   types, (S-3I)(S+4I) = -G and its mod-7 form, S g_i = 0, tr S² = 420; PROVED (choice-free),
   none refutes a `QuotientSystem` (docs/hZ2_quotient.md).  Level-3 semi-negative cubes:
   docs/hZ2_plan.md (2026-10-21) records the 432 as PROVED at CNF scope on omarchy
   (z2_l3_20261021, drat-trim `s VERIFIED`, DRAT kept); the integration of 2026-10-23 did not
   re-inspect those logs, and the earlier Mac batch of 2026-10-20 kept none (EXPLORED).  The
   15132 positive level-3 leaves: PENDING.  Research log: docs/hz2_paths/01-14.
   K-type r07 (2026-11-20, note 75): Conway/Z2SymTree.lean (symmetry-folded cube trees: `fold`
   leaves relabel by a kernel-checked π with `permOK` and `fixG`; `kill`) and the generated
   Conway/Z2R07Sym{Data,OkA,Ok,}.lean (scripts/r07_sym/gen_lean.py; build one per `lake build`,
   one file exceeded -M1536).  `R07Sym.no_r07`, `noInvolution_of_ktype_cnfs_v2_r07` and
   `noInvolution_of_ktype_mixed_r07` (v1 or v2 file per type, so note 54's r08–r28 count) are
   PROVED (choice-free) as implications, axioms [propext, Quot.sound].  The 18404 cubes of
   `r07Cubes` are PROVED at CNF scope (omarchy r07_proved_20261120, all `s VERIFIED`; Lean
   export equals the solved set, base parts sha256-equal to `lake exe z2cnfktype2`;
   proofs/z2_r07_sym/).
   K-type r06 (2026-11-20, note 76): Conway/Z2SymCert.lean (levelled certificates: levels of
   entries (cube, none = DRAT | some ITree); `fold k i` leaves relabel by table permutation k,
   checked once by `permGood`, onto entry i of the next level; `chain_kill`, `none_of_chain`;
   PROVED (choice-free), axioms [propext, Quot.sound]) and the generated
   Conway/Z2R06Cert{Perms,Data0,Levels,Ok0,OkP0,}.lean (scripts/ktype_sym/gen_cert.py from
   proofs/z2_r06_sym/r06.json).  `R06Cert.no_r06` and
   `R06Cert.noInvolution_of_ktype_mixed_r06_r07` (Conway/Z2R06R07Hook.lean; v1 or v2 file per
   type r ∉ {0, 6, 7}) are PROVED (choice-free) as implications, axioms [propext, Quot.sound].
   The 151 cubes of `r06Cubes` are PROVED at CNF scope (omarchy ktype_sym_20261120, CaDiCaL
   2.1.3, all `s VERIFIED`; audit `bad 0` on omarchy and again on the Mac; Lean export equals
   the solved set; base parts sha256-equal to `lake exe z2cnfktype2`; kernel negative controls
   in proofs/z2_r06_sym/lean/).  Lean wrapper stems must not contain a dot (`with_suffix`
   makes `build_Conway.X` and `build_Conway.Y` collide).  Open K-types: r00 (K = ∅) and
   r01–r05 (r04/r05 certificate runs on omarchy, ktype_sym_20261120).
   K ≠ ∅ universal (2026-11-22, note 77): no flip-invariant residual has a K edge (all of r01–r28)
   is COMPUTATIONALLY VERIFIED, not PROVED. Catalog-B dual run (Engine A and Engine B, 259,111
   blocks, 0 solutions each; final manifest 83 × OK; proofs/z2_kne_catB_audit/), glue and rules
   PROVED (choice-free) in Conway/Z2KNonEmpty{Reduction,Glue,Rules,Stab}.lean, criteria 2/3 by the
   accepted judgement of note 77 §5. Lean hook (Conway/Z2KNonEmptyHook.lean): `NoKEdge` (the claim of the
   run as a Lean Prop), `noKEdge_of_cases9` (the nine catB cases suffice, via
   `exists_canonical_case9`), `noInvolution_of_noKEdge_cnfKE` and `noInvolution_of_cases9_cnfKE`
   (hZ2 from `NoKEdge` and the 12 K = ∅ subcase CNFs), PROVED (choice-free) as implications,
   axioms [propext, Quot.sound]. `NoKEdge` itself is COMPUTATIONALLY VERIFIED, not PROVED, so at
   Lean level r01–r05 stay open. hZ2 reduces to r00 (K = ∅), which is PENDING. Planned (2026-11-22, not
   started): make `NoKEdge` PROVED by kernel-checking catalog, Farkas certificates and Stage 2
   search; first a local pilot to measure kernel cost (note 77 §7a). Building the chain
   on the Mac: `Conway.Z2CnfCuts2` and `Conway.Z2KTypeChunks.C16` exceed the 2 GiB wrapper
   (C16 peak 2.14 GiB); build them with a plain one-target `lake build` at nice 10.
   16-direction `r00`/`hZ2` audit and structural modules (2026-11-28/29, note 78,
   `docs/hz2_paths/78_r00_16directions_audit.md`): 12 non-§8 directions (Batches 1–3) and 4 §8
   lattice directions (Batch 4) all passed audit without closing `r00` or `hZ2` (both remain
   PENDING). Four verified Lean modules were integrated:
   - `Conway/Z2TTSGrid.lean`: `var_zero`, `tts_m7`, `grid_perfect`, `tts_sums_m7`, `conway_deg_14`,
     `grid_nonadj_diag`, `grid_outside_le_one` PROVED (choice-free), `[propext, Quot.sound]`;
     `grid_sums_m7`, `grid_var_zero_only_m7` PROVED (choice-free), no axioms; `conway_grid_perfect`
     (bridged to `ConwayAdj`) PROVED (classical), `[propext, Classical.choice, Quot.sound]`.
   - `Conway/Z2ApexCycle.lean`: 16 theorems PROVED (choice-free) (`apex_partner_avoids`,
     `index_exclusive`: no axioms; `sq_mod8`, `sumSq_mod8`: `[propext]`; `conway_apex_partner_avoids`,
     `conway_index_exclusive`, `mate_not_apex_sys`, `t7_m7`, `c8_m7`, `c8_m7_odd`,
     `colour_closes_iff_even`, etc.: `[propext, Quot.sound]`).
   - `Conway/Z2MateBase.lean`: 16 theorems PROVED (choice-free), `[propext, Quot.sound]` (`X_B`/`Z_B`/
     `Y_B` blocks on `QuotientSystem`, `X_B_diag_mod4`, `cycSign_odd`, `m7_d3_ge`, `m7_d4_ge`).
   - `ConwayLattice/ConwayLattice/Order2Frame.lean`: `Mp_sys_sq`, `frame_gram_sys`, `dual_eq_eig_sys`,
     `char_norm_sys_mod8` ($B(w, w) \equiv 2 \pmod 8$ directly on `QuotientSystem`), and
     `no_polarity_le_one` (tight $t = 7$ core of Theorem B $\min N^* \ge 8/7$) PROVED (classical),
     `[propext, Classical.choice, Quot.sound]`; 8 finite arithmetic kernels for Theorem R ($d = 2$,
     $K_2 = \sqrt{7}\mathbb{Z}^2$, `no_root_in_K`, `root_ab_bound`) PROVED (choice-free) (4 none,
     4 `[propext, Quot.sound]`). Passing to $d = 2$ and Borcherds' 156 odd unimodular lattices cites
     van der Blij, Conway–Sloane oddity, and Borcherds 1985 (not formalized).
   Discredited historical reports (bannered 2026-11-29): `proofs/borcherds_lattices/audit_report.md`
   (wrong rank 24 vs 22; wrong odd-lattice count 132 vs 156; no search run),
   `proofs/z2_h8/audit_report.md`, and `proofs/z2_h10/audit_report.md` (vacuous 3-regular $k_e = 8, 10 > 7$
   CNFs; DRAT certifies CNF scope only, not exclusion of $h = 8$ or $h = 10$). Note: for root filter
   F1 ($a^2 + b^2 = 14 - h$), $h = 8$ ($14 - 8 = 6$) has no two-square solution; only $h \in \{9, 10\}$
   loosen F1 beyond $|a|, |b| \le 1$.
   `r00` D1 reduction, 7-adic oddity, `M_sS` exact square, and `W15` Hasse–Witt / reciprocity
   (2026-12-03/05, notes 80–84): `r00`, `hZ2`, and `3K_2` remain PENDING.
   - Note 80 (`docs/hz2_paths/80_r00_d1_reduction_audit.md`): `Conway/Z2D1Reduction.lean` and
     `Conway/Z2R00CombCuts.lean` (112 PROVED choice-free `L3–L5` & `sym_d1` theorems), plus
     `ConwayLattice/ConwayLattice/FC99Bridge.lean` (PROVED classical).
   - Note 81 (`docs/hz2_paths/81_milgram_vanderblij_r13_formalization.md`): `M1–M9`
     (`QuadraticGaussSumSign`, `VanDerBlij`, `DiscriminantGroupMilgram`, `R13Bridge`,
     `R13Downstream`) PROVED (classical), `[propext, Classical.choice, Quot.sound]`.
   - Note 82 (`docs/hz2_paths/82_corank0_minor_square_sylvester.md`, commit `6270347`):
     `ConwayLattice/ConwayLattice/Corank0SqBridge.lean` (16 decls, PROVED classical,
     `[propext, Classical.choice, Quot.sound]`); retracts buggy `check_3k2_on_438.cpp`
     (`GPROJ[t]` global-overwrite bug; `3K_2` stays PENDING).
   - Note 83 (`docs/hz2_paths/83_wave5_msS_exact_square_hasse_w15_and_v4.md`, commit `b972318`):
     `MsSExactSquare.lean` (13 decls), `MsSHasse2Adic.lean` (13 decls), and
     `MsSHasseW15Bridge.lean` (7 decls) — all 33 PROVED (classical), `[propext, Classical.choice,
     Quot.sound]`; closes `openai/math` Families `266a` (level-4 coupled $(Q,S)$ moment/PSD
     feasible on `m=7 kneser0_noC4`) and `173` (symbolic/Edmonds rank $K$-blind) as dead ends
     (EXPLORED); audits clean-room `engine2_d1_v4` (EXPLORED).
   - Note 84 (`docs/hz2_paths/84_wave6_hilbert_witt_and_v5.md`, commit `c868ef0`):
     `BareissTelescoping.lean` (55 decls: 3 choice-free, 52 classical),
     `HasseWittInvariance.lean` (18 classical: Witt chain equivalence & Hasse–Witt invariance),
     `HilbertReciprocity.lean` (20 decls: 1 choice-free, 19 classical), and
     `HilbertReciprocityW15.lean` (9 classical: `pivot15_leadingMinors_hasse`,
     `pivot14_leadingMinors_hasse` at every prime $p$ on `QuotientSystem Q S`; build/verify
     bridge at `-M4096 -j1`, 136 MB peak physical footprint). Clean-room `engine2_d1_v5`
     (EXPLORED, Gate 0 55,737/55,737 vs `qf.py`, 24/24 `cal24` 0 survivors; corank-2 rank-13
     rule has an auditable hand proof, Lean formalization PENDING).
   `r00` COMPUTATIONALLY VERIFIED (2026-12-10, note 85,
   `docs/hz2_paths/85_r00_computational_verification.md`): `NoR00Line0Min` (K = ∅, line 0
   of minimal tier) is COMPUTATIONALLY VERIFIED, not PROVED.
   - Runs: Run 2 (`engine2_d1_v5b`, 2,848 blocks) and Run 1 (`engine1_d1_v2` Part A, 462;
     `engine1_d1_v3` Part B, 2,386), 0 survivors each; `FULL_2848_AUDIT_STATUS PASS`.
   - Criterion 2: accepted by the user on 2026-12-10. 542 blocks differ only at depth 3
     (Engine 1 keeps extra leaves with no children); depths 4–7 and the verdicts agree.
   - Criterion 5: bundle `proofs/z2_r00_cv/` (274 files, master `SHA256SUMS.txt` 273/273 OK; the
     builder's manifest is kept as `SHA256SUMS_builder.txt`). The coordinator built it because
     the builder hashes the Engine 2 source, which clean-room agents may not touch.
   - Stage 3 (comparator + nanoda + Lean kernel in landrun, omarchy
     `~/conway_kit/stage3_audit_20261209/`) passes on 11 modules and 126 declarations. The
     kit's `run_stage3_check.sh` was defective; its replacement is `stage3_driver.py`.
   - Hooks: `Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min` (PROVED (choice-free),
     [propext, Quot.sound]) and `R00GrandHook.conway_aut_trivial_of_noKEdge_noR00Line0Min`
     (PROVED (classical), [propext, Classical.choice, Quot.sound]), as implications.
   - Consequence: hZ2 and Aut(G) = {1} are COMPUTATIONALLY VERIFIED, never PROVED by this
     route; the existence of the 99-graph remains open.
   - Caveat: the Mac launchd agent `com.conway.r00.mac.overnight` still writes into
     omarchy `run1_e1_d1/blocks/`; the 462 Part A summary logs match `SNAPSHOT_20261205.sha256`.
   - The `/egm` + `unslop` review of note 85 is pending.
3. (superseded 2026-10-21 by `conway_no_z3_fixed3`; history) `hF3 : Z3Fixed3CnfUnsat` — any ONE of three Lean-exported routes is refuted:
   (1) `cnfFixed3 4` (`lake exe z3fixed3cnf`, fixed3_tr04.cnf);
   (2) `cnfFixed3NF` (normal form, fixed3_nf.cnf);
   (3) all 24 case CNFs `cnfCase r`, r ∈ `Cases.reps` (`lake exe z3fixed3cases`).
   Lean side PROVED (choice-free):
   - `Z3Fixed3Trace.trace_cases'` (tr B ∈ {4, 18}) and `Z3Fixed3Mod3.induced_trace_four`
     (tr B = 4: counting oriented triangles with `orbit_count` gives 462 ≡ 2 + 2K (mod 3),
     K = number of triangle orbits = tr B / 2; the branch tr B = 18 needs no SAT run);
   - `Z3Fixed3Normal.exists_normalC` (neighbour orbits in blocks 3..6, 7..10, 11..14,
     matching {3,4},{5,6}, identity matchings from the first block);
   - `Z3Fixed3Cases.block15` (the 15 x 15 block equals the table `T` of the configuration
     read off the matrix) and `Z3Fixed3Sym.exists_rep_table` (24 representatives; the 216
     relabellings are data checked in the kernel by `decide`);
   - soundness and graph-level bridges: `conway_no_z3_fixed3_of_cnf4`,
     `conway_no_z3_fixed3_of_cnfNF`, `conway_no_z3_fixed3_of_cases`.
   Refutations PENDING; runs on omarchy: ~/conway_kit/fixed3_nf_lean_20261017 (CaDiCaL,
   Kissat, ParaFROST `-no-sigmalive` on fixed3_nf.cnf, 48 h) and
   ~/conway_kit/fixed3_cases_20261017 (24 cases, CaDiCaL + DRAT, 3 in parallel, 6 h triage;
   files rebuilt there from fixed3_tr04.cnf plus unit tails and accepted only on a sha256
   match with the Lean export).  The older DRAT certificates under proofs/z3_fixed3/ are
   INVALID (shared auxiliary variables; planted contradiction) — see audit_report.md there.
   Route (4), W symmetry breaking (Conway/Z3Fixed3WSort.lean, PROVED choice-free): the 20 W
   orbits 15..34 were never ordered, so each case kept an S₂₀ symmetry.  `bn_of_table` (each
   case representative is BlockNormal), `exists_rep_sorted` (sort W by `wkey`, the three block
   patterns read lexicographically), `wClauses` (94905 aux-free pattern clauses between
   consecutive W rows, sound by `rowBlock`), `cnfCaseW r`, `no_trace4_of_casesW`,
   `conway_no_z3_fixed3_of_casesW`; exporter `lake exe z3fixed3casesw` (writes wtail.txt and
   the 24 full files; rebuild = fixed3_case<r>.cnf + wtail.txt, sha256-checked).
   Runs: ~/conway_kit/fixed3_w_20261017 since 2026-10-17 20:09 (24 cases, 3 in parallel, 12 h
   triage, CaDiCaL + DRAT + drat-trim).  The unordered-W case queue was stopped (cases 0, 1, 10
   had timed out at 6 h; 13, 144, 14 stopped after 48 min).
   Lessons: a DRAT `s VERIFIED` only certifies the CNF; inspect the core (`drat-trim -c`)
   when a hard instance dies in few conflicts.  In Lean, `omega` on a conjunction goal or
   with an ↔ hypothesis pulled `Classical.choice`; prove each conjunct separately.
   `Nat.xor` does not reduce under `rfl`; use `decide` after removing free variables.
4. (removed 2026-10-16) `Z3FpfTraceDichotomy` — fpf automorphism-edge count
   ∈ {18, 81} — is now the theorem `conway_z3_fpf_trace_dichotomy_holds`,
   PROVED (choice-free) in `Conway/Z3FpfTraceDichotomy.lean` from
   `Conway/SquareZeroTrace.lean` (T ≡ 6 mod 7) and a triangle-tuple orbit
   count (T ≡ 0 mod 3).  Check: `lake build Conway.Z3FpfTraceDichotomy`.
   In that module, `omega` on a negated conjunction and the `split` tactic
   introduced `Classical.choice`; nested `if` on atomic tests avoids it.
   `rw [...] at h` on a `tsum` over 323433 tuples tried to unfold it
   (> 10 min); use typed `have` + `generalize` before `omega`.
5. (superseded 2026-10-21 by `conway_no_z3_fpf`; history) `hT6 : Z3FpfT6CnfUnsat` — for every level n ≤ 5, the Lean-exported t = 6 CNF
   `cnfT6 n` (`lake exe z3t6cnf`) OR its strengthened version `cnfT6L n`
   (`lake exe z3t6lcnf`) OR every σ case `cnfT6S n b` (b ≤ n, n - b even,
   (n, b) ≠ (2, 0); `lake exe z3t6scnf` writes all 12 files) is unsatisfiable.
   Lean side PROVED (choice-free):
   `T6.normalize_t6`, exhaustive split, `CnfT6.cnfT6_sound`
   (Conway/Z3FpfT6.lean, Conway/Z3FpfCNFIneq.lean, Conway/Z3FpfCNFT6.lean);
   `T6L.lemA/lemB1/lemB2/lemC` (Conway/Z3FpfT6Local.lean: around the triangle
   orbit 0 the 12 neighbour orbits carry a shift-0 perfect matching and a
   shift-1 permutation, every other orbit meets them twice per shift) and
   `CnfT6L.cnfT6L_sound` (Conway/Z3FpfCNFT6L.lean).  Refutations PENDING.  The
   2026-10-16 cnfT6 runs hit 21 h without a result and were stopped by a reboot;
   cnfT6L runs started 2026-10-17 under ~/conway_kit/t6l_lean_20261017 (48 h,
   nice 10).  Counting (σ, φ) up to relabelling gives 12550 classes for n ≤ 5, too
   many for a full case split.  The σ normal form is PROVED (choice-free):
   `T6S.sigma_normal` (Conway/Z3FpfT6Sigma.lean) relabels the T-block [1, n] and
   the N-block [6, 17-n] by rank keys so that the shift-0 matching inside P is
   `cp n b`; `CnfT6S.no_sysT6_of_cnfS` (Conway/Z3FpfCNFT6S.lean) adds 132 unit
   clauses to `cnfT6L n` per case.  Lean lessons from that module: a negated
   conjunction anywhere in the context (not only in the goal) makes `omega` pull
   `Classical.choice` — `clear` it first; `(⟨…⟩ : isS …)` elaborates to the unfolded
   type, so `rw [if_pos …]` misses the folded `if` — use `show isS … from ⟨…⟩`;
   `omega` treats `Fin.val` and `fun x => ↑x` as different atoms.
   cnfT6S runs: ~/conway_kit/t6s_lean_20261017 (12 cases, 6 in parallel, 48 h,
   nice 10; the six cnfT6L runs were stopped after 26 min, s UNKNOWN).  Case
   (n, b) = (2, 0): PROVED at CNF scope (CaDiCaL `s UNSATISFIABLE` in 37 s,
   drat-trim `s VERIFIED`, core 4609 clauses local to orbits 0, 1, 2;
   proofs/z3_fpf_t6s/), and also PROVED (choice-free) in Lean, read off that
   core: `T6P.tt_pair_n_ge3` (Conway/Z3FpfT6Pair.lean) shows that a σ pair of two
   triangle neighbours t1, t2 of orbit 0 forces n ≥ 3 (each orbit ≥ 18 - n has at
   most one edge to {t1, t2}, by the equations (t, t, u) and (t1, t2, u); the
   masses give 2(12 - n) ≤ 15 + n), so `T6P.no_case_2_0`.  For n = 3 the bound
   is tight (18 ≤ 18); for n = 4, 5 it has slack.  The other 11 cases are PENDING.
   Conway/Z3FpfT6Cover.lean (2026-10-19, docs/hT6_structure.md): `T6C.tt_cover`: for a
   T-T pair, every orbit of Cov n = [n+1, 5] ∪ [18-n, 32] meets the pair exactly once
   (row mass 10 + 10 on the 20 orbits of Cov n, each at most 1), for every n ≤ 5, without
   `CountT6`.  `CnfT6C.cnfT6C n b` = `cnfT6S n b` + 20 six-literal at-least-one clauses
   per T-T pair (`coverClauses_length`: (2,0), (3,1), (4,2), (5,3): +20; (4,0), (5,1): +40;
   the other six cases (0,0), (1,1), (2,2), (3,3), (4,4), (5,5) are unchanged, sha256 equal
   to T6S).  The exporter skips (2,0), already refuted at CNF scope, so it writes 11 files.
   `cnfT6C_sound`, `no_sysT6_of_cnfC`, `conway_no_z3_fpf_t6_of_cnfC` PROVED (choice-free),
   axioms [propext, Quot.sound] (`coverClauses_length`: [propext]); exporter
   `lake exe z3t6ccnf`.  `Z3FpfT6CnfUnsat` takes the cnfT6C cases of a level as a fourth
   alternative, and `cnfT6N` (Conway/Z3FpfT6NRow.lean, `lake exe z3t6ncnf`) as a fifth.
   `n_cov_mass` is PROVED (choice-free): every N-orbit has mass 10 on Cov n, agreeing with
   `lemC` by 12 · 10 = 20 · 6, so no σ-case is excluded. The new clauses are the negative
   units that vanishing forces. `(0, 0)` gains none. Refutations of `cnfT6N` are PENDING.
   `ConwayCNF.unsat_append`, `CnfT6C.unsat_of_cnfT6S`, `CnfT6N.unsat_of_cnfT6C`
   and `CnfT6N.unsat_of_cnfT6S` are PROVED (choice-free), axioms [propext]: a
   refutation of `cnfT6S n b` or `cnfT6C n b` is a refutation of `cnfT6N n b`.
   `GrandClassification.hT6_of_cases` is PROVED (choice-free) as an implication,
   axioms [propext, Quot.sound]: those 11 `cnfT6N` refutations give
   `Z3FpfT6CnfUnsat` by the fifth disjunct of each level, so a T6C certificate
   and a T6N certificate on the same level can be mixed. The 11 refutations
   themselves are PENDING. hT6 stays PENDING as a CNF hypothesis; on
   feat/aut-trivial-reduction the discriminant route (ConwayLattice/, PROVED (classical))
   replaces it, so these lemmas are not on the path to Aut(G) = {1}.
   Refutations PENDING: proof-free 6 h triage of the five cover cases under
   ~/conway_kit/t6c_triage_20261019 (started 2026-10-19 18:43; any verdict there is EXPLORED
   until a DRAT rerun is `s VERIFIED`).
   Conway/Z3FpfT6Links.lean (2026-10-19): `row_split_T`/`t_cov_mass` (mass 10 on Cov n for
   every T-block orbit), `tn_link` (Σ_{Cov} B t j · B k j = 2 for a T-N pair), and
   `tt_disjoint_link` (= 5 for two unpaired T-block orbits), PROVED (choice-free), axioms
   [propext, Quot.sound].  No case has been excluded from them yet.
   The older Python-encoder campaign left no verifiable certificate.
6. (superseded 2026-10-21 by `conway_no_z3_fpf`; history) `hT27 : Z3FpfT27CnfUnsat` — the six Lean-exported CNFs (cnfB 6/7/8/9/11,
   cnfS10) unsatisfiable; certified externally by CaDiCaL + drat-trim under
   proofs/z3_fpf_t27/ (`s UNSATISFIABLE` + `s VERIFIED`).  PROVED at CNF
   scope only.

Audit commands used:

```bash
lake build Conway.GrandClassification   # one heavy target per lake build
python3 -I -B scratch/lead_bounded_20261007.py scratch/grand_review_20261016/<stem> \
  /bin/sh -c 'cd "$1" && shift && exec "$@"' sh "<repo>" \
  lake env lean Conway/GrandClassification.lean
python3 -m pytest tests/test_grand_classification_axioms.py -q
lake exe z3t27cnf <fresh dir>   # compare sha256 of the six CNFs vs instances/z3_fpf_t27/
```

No `sorry` token occurs outside comments in `Conway/*.lean`; the sorry stubs
(`z3_fpf_orbit_matrix_nonexistence`, `z3_fixed3_orbit_matrix_nonexistence`,
`conway_no_z3_fpf_t27_certified` and the unconditional wrappers) were deleted
in favor of the named hypotheses above.
