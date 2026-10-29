# Path 10. The twin-edge count split in the 42-orbit quotient

Date: 2026-10-22. Status of hZ2: **PENDING**. Every solver result below is on a Python-encoded CNF, so it is **EXPLORED** even when drat-trim verifies it. A certified route needs a Lean-exported CNF with a soundness proof (see "What a certified route needs").

Update 2026-10-23: Theorem P is PROVED (choice-free) in Lean. `Matrix99.Z2NoTwinEdge.noTwinEdge` (Conway/Z2NoTwinEdge.lean, axioms [propext, Quot.sound]) excludes a twin matching edge for every edge, and `noInvolution_iff_q0` reduces hZ2 to case q0. See 12_theoremP_lean.md. Where this note calls Theorem P hand-derived, it predates the formalization.

## Setting

01_twin.md split the residual CNF (Lean export `Z2_case2.cnf` minus its two partner units) by the number of twin edges:
- ≥ 2: refuted at CNF scope (core 201,688 clauses).
- T1 (exactly edge 0) and T0 (none): both `s UNKNOWN` after 4 h.

Here the same split is posed on the 42-orbit quotient (`Conway/Z2Quotient.lean`, encoder `scripts/z2_quotient_cnf.py`). By 09_twin_edges.md Step 1, edge i is twin exactly when Q(o, mate o) = 2 for the 12 orbits o over bases through i. Call this "quotient-twin". At the quotient level the cases are again a partition: q2 (edges 0 and 1 quotient-twin, which covers ≥ 2 by the 2^7⋊S7 relabelling symmetry), q1 (edge 0 only), and q0 (none).

There are two encodings:
- **full**: P, B and s, with row, (Ue), (U), (S) and (So). This is the encoder's output plus the restriction. `qall_full` is byte-identical to `../z2_quotient_20261021/z2_quotient.cnf` (sha256 cb4ce206…).
- **even**: P and B only, with row, (Ue) and (U). s, (S) and (So) are dropped, so this is a relaxation. Every quotient system satisfies it, by `quotient_U`, `quotient_Ue` and `Q_row`. Check: the actual quotients of Γ₃ and Γ₄ (k = 22, non-twin) satisfy the k = 22 even CNF; with one B entry removed they do not (pysat, `qcheck.py`).

Generator: `qcnf.py` (scratchpad; copy in omarchy `~/conway_kit/z2_twincount_20261022/`, sha256 in `provenance.txt` there).

## Results

| instance | vars / clauses | CaDiCaL 2.1.3 | Kissat 4.0.4 | DRAT |
|---|---|---|---|---|
| q2_even | 168,315 / 1,004,223 | `s UNSATISFIABLE`, 1,819 conflicts | `s UNSATISFIABLE`, 1,687 | drat-trim `s VERIFIED`, core 7,431 clauses |
| q2_full | 328,125 / 1,849,284 | `s UNSATISFIABLE`, 1,701 | `s UNSATISFIABLE`, 1,680 | — |
| q1_even, q1_full, q0_even, q0_full, qall_even | | running (cap 3 h) | running | |

On the even quotient, two twin edges die in under 2,000 conflicts. On the residual they needed 165,738. The core of q2_even uses only:
- the one-2-per-row clauses of the 22 orbits through edges 0 or 1;
- (Ue) on 100 (orbit, edge) pairs;
- (U) on 51 orbit pairs.

It does not use the row sum 12. Of the 51 (U) pairs, 30 are pairs of orbits over disjoint bases {0, a}, {1, b}, 10 are pairs that share one edge, and 11 are mate pairs. So the contradiction lies mainly among the 22 kind-2 orbits through 0 or 1. The 20 inside orbits enter only through (Ue).

## Hand proof of the q2 case, read off the core

Status: **PROVED (choice-free) in Lean**, axioms [propext, Quot.sound]: `Matrix99.Z2TwoTwin.noTwoTwin` in `Conway/Z2TwoTwin.lean` (674 lines; `lake build Conway.Z2TwoTwin`, 2026-10-22). It states that no flip84-invariant Conway residual X has Q X (lo c) (hi c) = 2 for every edge-pair c through edge 0 or edge 1 (`TwoTwin X`). The Lean names of the steps below are `sB_meetg` (F1), `sB_le1g` (F2), `sB_oneG` (F3), `agree` (F4), `tri` (F5), and `count` with `no_two_twin` (F6). The Lean statement is for edges 0 and 1. The version for any two edges needs the relabelling of `Conway/Z2Cases.lean` (`relabel`) carried through Q, which is not written. It uses only the one-2-per-row clauses (`Q_row` and the (U) diagonal), (Ue) (`quotient_Ue`) and (U) off the diagonal (`quotient_U`). So it is a statement about every even quotient system, and hence about every flip84-invariant Conway residual. This fills the gap (R) of 09_twin_edges.md, for the quotient.

Edges 0 and 1 are quotient-twin, and X = {2, …, 6}. Write x_a, x̄_a for the two orbits over {0, a}, and y_b, ȳ_b for the two over {1, b}. All 22 orbits over bases meeting {0, 1} have their partner on the mate (kind 2). Mq(o, w) is the number of shared edges.

**F1** ((Ue) at both edges of a kind-2 orbit o). The mass 2 at each edge of base(o) sits on the mate. So o has no B-neighbour through either edge of its base, and no Q-entry other than the mate there.

**F2** ((U) at (o, mo) for o of kind 2). (Q²)[o, mo] = 4 − 2 − 2 = 0. So every w ∉ {o, mo} has Q(w, o) · Q(w, mo) = 0, hence Q(w, o) + Q(w, mo) ≤ 1. Here w ≠ partner, so both entries are ≤ 1.

**F3** ((Ue) at an edge outside the base; uses k = 14).
- (a) For a ∈ X, (Ue) of x_a at edge 1 is mass 4 on the orbits through 1. By F1 the bases {0, 1} and {1, a} carry nothing. That leaves the 4 bases {1, s}, s ∈ X∖{a}, each carrying at most 1 by F2. So each carries exactly 1: x_a is B-adjacent to exactly one of y_s, ȳ_s. By F2 at (x_a, x̄_a), y_s meets at most one of x_a, x̄_a. So x̄_a takes the other one, and this defines a bijection σ_{as}: {x_a, x̄_a} → {y_s, ȳ_s}.
- (b) For an inside orbit w over e ⊂ X, (Ue) at edge 0 is mass 4. By F1 the two bases {0, s}, s ∈ e, carry nothing. That leaves 4 bases ({0, 1} and {0, s}, s ∈ X∖e), each at most 1 by F2. So for a ∈ X∖e, w meets exactly one of x_a, x̄_a, written χ_a(w). The same holds at edge 1, giving ψ_b(w) ∈ {y_b, ȳ_b} for b ∈ X∖e.

The number 4 of free bases is m − 3 with m = 7. That is the only place where k = 14 enters.

**F4** ((U) at (x_a, y_b), a ≠ b in X; Mq = 0). Q²[x, y] = 2Q(x̄, y) + 2Q(x, ȳ) + c(x, y), with c the number of common B-neighbours.
- If y = σ_{ab}(x): Q(x, y) = 1 and the other two entries are 0, so c = 3.
- Otherwise: Q(x, y) = 0 and Q(x̄, y) = Q(x, ȳ) = 1, so c = 0.

By F1, the B-neighbours of x_a avoid edges 0 and a, and those of y_b avoid 1 and b. So the common ones are inside orbits over the triangle X∖{a, b}, 6 orbits in all. Each of them has one χ_a-colour and one ψ_b-colour (F3b). The counts 3, 0, 3, 0 force ψ_b = σ_{ab} ∘ χ_a on all 6.

**F5** (transport). Let a ≠ a′ in X and T = X∖{a, a′}, a triangle. For s ∈ T, let e_s = T∖{s}. The base e_s lies in the triangles X∖{a, s} and X∖{a′, s}. By F4 twice, on the two orbits over e_s we have σ_{as} χ_a = ψ_s = σ_{a′s} χ_{a′}. So χ_{a′} = τ_s ∘ χ_a there, with τ_s = σ_{a′s}⁻¹ σ_{as}.

**F6** ((U) at (x_a, x_{a′}) and its three variants; Mq = 1). Q = 0 and both partner terms vanish (F1 at edge 0). So c = 4 − 1 = 3 for each of (x_a, x_{a′}), (x_a, x̄_{a′}), (x̄_a, x_{a′}) and (x̄_a, x̄_{a′}).

By F1 the common B-neighbours lie among the y-orbits over {1, s}, s ∈ T, and the inside orbits over the bases e_s of T.
- Over {1, s}: x_a and x_{a′} pick σ_{as}(x_a) and σ_{a′s}(x_{a′}). These are equal iff τ_s(x_a) = x_{a′}.
- Over e_s: by F5, the orbits with χ_a = x_a have χ_{a′} = τ_s(x_a).

Let n_s be the number of the two orbits over e_s with χ_a = x_a. The other 2 − n_s have χ_a = x̄_a. Put S⁻ = {s ∈ T : τ_s(x_a) = x̄_{a′}}, so that τ_s(x̄_a) = x_{a′} exactly for s ∈ S⁻. Then:

- c(x_a, x̄_{a′}) = Σ_{s ∈ S⁻} (1 + n_s) = 3
- c(x̄_a, x_{a′}) = Σ_{s ∈ S⁻} (1 + 2 − n_s) = 3

Adding: 4 |S⁻| = 6. No integer solves this. ∎

So there is no even quotient system, hence no quotient system, with two quotient-twin edges. By Step 1 of 09, the same holds for twin edges of a flip84-invariant Conway residual. This agrees with q2_even being UNSAT in under 2,000 conflicts. It is independent of the residual CNF result (core 201,688 clauses) in 01_twin.md.

## Probes on the kind-2 graph

K is the graph on the 7 edges whose edges are the bases with Q(o, mate o) = 2. The 1,044 graphs on 7 vertices, minus the 34 with two vertices of degree 6 (case q2), give 1,010 cubes of 21 units on P(o, mate o). They cover q1 and q0 up to the 2^7⋊S7 relabelling symmetry, which preserves the CNF (`group_check` in the encoder). 122 of them have one vertex of degree 6 (q1). Generator: `kcubes.py` with `graphs7.py` (orderly generation; counts 1, 2, 4, 11, 34, 156, 1044 as in OEIS A000088).

### Sweep 1 (Mac, pysat CaDiCaL 1.5.3, `qall_even.cnf` + the 21 cube units as assumptions, 20,000-conflict budget per cube, 4 incremental workers)

Learned clauses carry over between cubes in a worker. That is sound, since they are implied by the CNF, but no DRAT is written. Every verdict here is EXPLORED; certification reruns go to omarchy.

- 976 cubes `UNSAT` within the budget. No cube `SAT`.
- 34 cubes undecided: 0, 76, 278, 282, 287, 541, 543, 655, 656, 854, 897, 899, 901, 918, 936, 937, 939, 951, 952, 957, 958, 985, 989, 993, 994, 998, 999, 1002, 1004–1009.
- Every undecided cube has a sparse K: at most 7 kind-2 bases and maximum degree ≤ 4. The one exception is 854, the star K₁,₆: edge 0 twin and no other kind-2 base. It is the only open cube of case q1.
- Every cube with at least 8 kind-2 bases, and every q1 cube other than the star, died. The mean number of conflicts falls with |K|: about 1,500 at 8–10 bases, under 100 from 14 on.

So, if these verdicts are confirmed, case q1 reduces to the single statement "edge 0 twin and no other base of kind 2", and case q0 to 33 sparse graphs K.

Cube 76 (|K| = 7) on omarchy, CaDiCaL 2.1.3 with DRAT: `s UNSATISFIABLE`, 20,511 conflicts, drat-trim `s VERIFIED`.

### Hard roots (2026-10-22, from 11:29)

**Per-root runs.** omarchy, `run_cubes.sh`: `qall_even.cnf` + cube units, CaDiCaL 2.1.3 with DRAT, cap 3 h, then drat-trim. Three batches run, `status_cubes.log`.

| cube | |K| | result | conflicts | drat-trim |
|---|---|---|---|---|
| 76 | 7 | `s UNSATISFIABLE` | 20,511 | `s VERIFIED` |
| 936 | 6 | `s UNSATISFIABLE` | 79,603 | `s VERIFIED` |
| 541 | 6 | `s UNSATISFIABLE` | 334,630 | `s VERIFIED` |
| 543 | 6 | `s UNSATISFIABLE` | 22,316 | `s VERIFIED` |

The other 30 roots are still running.

**Adaptive split by partners (acc.py): withdrawn.** It splits an undecided cube on the partner of the next orbit, one child per class under the stabilizer.
- Bug: a node with every partner fixed has no children. Such a node, if still undecided, was dropped without a refutation. All "root closed" lines from that driver are void. The workers were stopped at 12:03.
- Strategy: on sparse K the tree is far too wide (5·10·16·15·25·… children along one path). Even nodes with every partner fixed were still undecided at 50,000 conflicts. Partners are not the right split variable for sparse K.

**Split by L (bases with Q(o, mate o) = 1), K = ∅: ineffective.** The 1,044 graphs L give 1,044 subcubes. The first 15 tried were all undecided at 20,000 conflicts. Stopped.

**More per-root verdicts.**
- 282 (`s UNSATISFIABLE`, 981,414 conflicts): drat-trim **`s NOT VERIFIED`**. Three deleted clauses were absent from the proof, and a RAT check failed at proof line 10,323,931. This fits a corrupted proof file; omarchy has a reproducible RAM bit flip (memtester, 2026-10-22). The verdict counts for nothing. Reruns: Kissat on omarchy, and CaDiCaL 2.1.3 + drat-trim built on the Mac (DRAT on the portable disk).
  (Correction 2026-10-29.) The count 981,414 comes from this rejected run (`status_cubes.log` on omarchy, lines 9–13) and is not a valid conflict baseline for 282; prompt_23_orchestrator.md used it as one. The omarchy CaDiCaL rerun of 2026-10-28 (no DRAT) on the byte-identical CNF took 798,042 conflicts, and its trace first differs from the 10-22 trace at report line 402 (27_even_vs_full.md). Certified even verdicts for 282: the Kissat 4.0.4 rerun (`rerun/kc_0282.kis.log`, 2,082,440 conflicts, `s VERIFIED`) and the Mac CaDiCaL run listed below.
- 287: `s UNSATISFIABLE`, 1,409,795 conflicts; drat-trim pending.
- 918: `s UNSATISFIABLE`, 1,517,385 conflicts; drat-trim pending.

**Strengthenings tried on the sparsest cubes (0, 1008, 1009, 854), Mac, pysat.** All of these are still undecided:
- full quotient with s, (S), (So): 200,000 conflicts;
- 175 lex-leader constraints (edge transpositions and flips that preserve K, first 400 base variables), cube 0: 1,000,000 conflicts;
- block bipartiteness: 1,000,000 conflicts.

The bipartiteness constraint says that for each edge v, the graph {Q ≥ 1} on the 12 orbits through v has no odd cycle. It follows from the star maps: if o_u is the orbit of {2v, u}, the block is P_μ + P_ν̃, with μ = μ_{2v} and ν̃ = ν̃_{2v} fixed-point-free involutions. It holds in all 297 + 891 + 33 + 2,673 control blocks. It is not in the even quotient, but adding it did not help.

### Status of the 34 hard cubes (2026-10-22, 15:45 CEST)

Certified: CaDiCaL 2.1.3 `s UNSATISFIABLE` and drat-trim `s VERIFIED` on the Mac, using the portable-disk tools. Omarchy verdicts were re-run on the Mac because of its RAM fault.
- 76, 282, 287, 541, 543, 655, 656, 918, 936, 937, 939, 952 (12 cubes).
- 957: `s UNSATISFIABLE` (254,781 conflicts) and drat-trim `s VERIFIED` on **omarchy only** (2026-10-22 14:55). It has not been re-run on the Mac, so the omarchy RAM caveat applies. (Correction 2026-10-22 18:40: this note first listed 957 as Mac-certified. The claim is false according to the current state of the repository; 11_sparse_cubes.md found the error.)
- 958: CaDiCaL `s UNSATISFIABLE` on the Mac (24,411,733 conflicts, 18:10). drat-trim is pending.

Open (21 cubes):
- 0 (K empty), 278, 854 (star K₁,₆, the only open q1 cube), 897, 899, 901, 951, 958, 985, 989, 993, 994, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009.
- Each of 0, 278, 854, 897, 899, 901, 1006, 1007, 1008 and 1009 reached the 3 h cap on omarchy at 3.6M–4.7M conflicts, with no verdict.
- Still running: 24 h runs on 0 (CaDiCaL and Kissat) and 278, until 2026-10-23 about 13:30; 854, 951 and 958 on the Mac with no cap; the other open cubes on omarchy with a 3 h cap.

The K edge count and maximum degree of each cube are in `kc/index.tsv`, in the scratchpad `tc/` directory and in omarchy `~/conway_kit/z2_twincount_20261022/kc/`.

### Long runs (from 2026-10-22 18:06)

Every open cube that ran on omarchy reached the 3 h cap. In batch 2 or 3 those were 897, 899, 901, 951, 958, 985, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009, each stopped at 3.3M–4.9M conflicts with no verdict. The batch drivers were then stopped, because their remaining queue would have repeated decided or already-capped cubes.

Current runs:
- omarchy, cap 24 h, CaDiCaL 2.1.3 with DRAT: cube 0 (also with Kissat 4.0.4) and cube 278, until about 2026-10-23 13:30.
- omarchy, cap 24 h, CaDiCaL **without** DRAT: 854, 1009, 1008, 1007, 1006, 1002, 1004, 897, 985, 989, 993, 994, 999, until about 2026-10-23 18:06. Sixteen DRAT files would have needed about 190 GB, against 167 GB free. CaDiCaL is deterministic: Mac reruns reproduced the omarchy conflict counts exactly. So any UNSAT here is EXPLORED until a DRAT rerun on the Mac is drat-trim `s VERIFIED`.
- Mac, no cap, with DRAT on the portable disk: 854, 951, 958. Then 985, 993, 998, 1002, 1005 and 989, 994, 999, 1004 queue in two lanes. A disk guard stops these lanes below 8 GB free.

Not running: 899, 901, 1005 on omarchy (1005 is in the Mac queue).

Lean lessons from Conway/Z2TwoTwin.lean, for AGENTS.md §5:
- `omega` timed out (whnf, 200,000 heartbeats) on a pure Nat goal whose hypothesis was a 20-deep `0 + (0 + …)` nest. `simp only [Nat.zero_add, Nat.add_zero] at h` first fixes it.
- `omega` also collects context facts such as `Mq x y = 1` and tries to reduce `Mq`, which is a sum over Fin 7. Move such arithmetic into a separate lemma.
- `(by omega : A ∨ B)` pulls in `Classical.choice`. Use `cases` on the Nat instead (`or01`, `split01`).
- Implicit arguments left to unification under `(by decide)` side goals (`tri` without `(e := …)`) cause whnf timeouts.

### Theorem P (2026-10-22, 18:45)

11_sparse_cubes.md proves by hand that no matching edge is twin at k = 14 (Theorem P). The proof was reviewed and re-checked by independent code (see the review there). This excludes case q1, including cube 854, and also re-proves q2. Status update 21:50: **PROVED (choice-free) in Lean**, axioms [propext, Quot.sound]: `Matrix99.Z2NoTwinEdge.noTwinEdge` (every edge, through `relabel`) and `noInvolution_iff_q0` (hZ2 iff no residual with all seven edges non-twin), in `Conway/Z2NoTwinEdge.lean`, which is untracked and not imported by `Conway.lean`. Re-checked by a second agent: `lake build Conway.Z2NoTwinEdge` is clean, there is no `sorry` or `axiom`, and the printed axiom sets are as stated. See 12_theoremP_lean.md. The remaining case is q0, the 20 open cubes without a twin edge: 0, 278, 897, 899, 901, 951, 958, 985, 989, 993, 994, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009. The 854 runs were stopped.

### Verdicts after 18:30 (2026-10-22)

- 278 (|K| = 4): `s UNSATISFIABLE` on the omarchy 24 h run with DRAT (19:02), drat-trim `s VERIFIED` there (23:13). It is certified on omarchy only, so the RAM caveat applies, and a Mac re-verification is pending.
- 993 (|K| = 5): `s UNSATISFIABLE` on the omarchy 24 h run without DRAT (20:07). A deterministic DRAT rerun on the Mac started at 21:12.
- 958: Mac drat-trim `s VERIFIED` (22:08), certified.
- 993: Mac rerun `s UNSATISFIABLE` (1,788,917 conflicts) and drat-trim `s VERIFIED` (21:40), certified.

Open q0 cubes with no verdict yet (17): 0, 897, 899, 901, 951, 985, 989, 994, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009. 278: verified on omarchy (23:13).

### 2026-10-23 morning

- 957: Mac rerun `s UNSATISFIABLE` (254,781 conflicts, same as omarchy) and drat-trim `s VERIFIED` (09:43). It is now Mac-certified; the proof is kept as `/Volumes/Untitled/conway_tools/certs/kc_0957.drat.zst`.
- The verified Mac proofs of 76, 282, 287, 541, 543, 655, 656, 918, 936, 937, 939, 952, 958 and 993 were recovered from the volume Trash, where a shell hook had redirected `rm`, and kept in `certs/` (zstd). `one.sh` now keeps each verified proof.
- 951 on the Mac was stopped by the disk guard at 09:39 (111,013,310 conflicts, no verdict). It still runs on omarchy.

(Further results are appended as they arrive.)
