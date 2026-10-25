# hZ2: prompts for the next three tasks

Date: 2026-10-23. Status of hZ2: **PENDING**.

Three self-contained prompts, one per task of the plan that follows docs/hz2_paths/14_q0_kind2_saturation.md:

- Prompt A, edges of K-degree 2 (mathematics). If it succeeds, only the four matching types of K remain.
- Prompt B, certified computation for the remaining K-types (engineering).
- Prompt C, K = ∅ (mathematics, needs a new idea).

Each prompt is pasted alone into a fresh agent. The output names do not collide. The mechanical integration and cuts task writes docs/hz2_paths/15_cnf_cuts.md. Prompt A writes note 16, prompt B note 17 and prompt C note 18. Agents that share the worktree must never run two Lean builds at once, because of the memory cap.

Order. Prompt A first: its result decides whether prompt B needs 29 K-types or 4. Prompt B can start in parallel on K = ∅, which reuses the existing partner subcases. Prompt C is open research.

## Prompt A: edges of K-degree 2

````text
You are working on hZ2 (no automorphism of order 2 with exactly one fixed point) of the Conway
99-graph project. Target: exclude every flip84-invariant Conway residual in which some matching
edge has exactly two kind-2 edge-pairs through it (K-degree 2). Hand derivation comes first;
computation only finds or checks certificates.

WHERE
- Worktree /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes,
  branch feat/hz2-cube-and-conquer. Work only there.
- Read first, in this order: AGENTS.md §1-§3, §5, §7 item 2;
  docs/hz2_paths/14_q0_kind2_saturation.md (all) and Conway/Z2Q0Deg3.lean;
  docs/hz2_paths/11_sparse_cubes.md §1-§2 (Theorem P and the twin-case structure);
  12_theoremP_lean.md; 10_twin_count.md ("Hand proof of the q2 case", F1-F6);
  13_q0_parity.md §2-§3 (Steps A, B, B′; unaudited, re-check what you use);
  docs/hZ2_twin.md §2 (star maps); docs/hz2_paths/15_cnf_cuts.md if it exists.

STATE (PROVED (choice-free), axioms [propext, Quot.sound])
- S1, `Z2Q0Deg3.sB_oneK`: a kind-2 edge-pair c gives every orbit over an edge-pair disjoint
  from c exactly one neighbour orbit over c (k = 14).
- Theorem P′, `Z2Q0Deg3.noKDeg3`: no edge has three kind-2 edge-pairs.
- `Z2Q0Deg3.noInvolution_iff_kdeg2`: hZ2 iff no residual whose kind-2 graph K has maximum degree
  at most 2.
- 25 of the 29 remaining K-types have a vertex of degree 2. If K-degree 2 is excluded, hZ2
  reduces to K a matching: four types (empty, one edge, two or three disjoint edges), cubes 0,
  1009, 1002 and 897.

ALREADY FAILED AT K-DEGREE 2 (do not repeat; note 14 §5)
One anchor point p = 0, with {0,1} and {0,2} of kind 2:
- T-local GF(2) on T = {1, 2, r}: consistent in all 34 symmetry classes of (μ_0, ν̃_0) on E_r.
- T-local MILP: feasible in 31 of the 34 classes.
- Full one-point orbit-option system (Φ(v), Φ(tv)) on all of Y, with every exact row: consistent
  modulo 2 in 6 of 6 random cases. The same system with three kind-2 edge-pairs is inconsistent.
- The orbit term f(o) of Theorem P is even on every pattern with c_r(o) = 1 and odd on every
  pattern with c_r(o) = 3, but mixed for c_r ∈ {0, 2}.
The note concludes that one anchor is not enough. A second anchor or the far-far adjacency
A_W is needed.

STRUCTURE TO USE (hand-derived in the previous session; re-derive and screen before relying on it)
Let edge 0 have exactly the kind-2 edge-pairs {0,1} and {0,2}.
- Vertex level of S1. The far vertices over {0,1}, Q₁ = {{0,2},{0,3},{1,2},{1,3}}, form a
  4-cycle. Every far vertex avoiding edges 0 and 1 (40 of them, W₀₁) has exactly one neighbour
  in Q₁. Each q ∈ Q₁ has 10 such neighbours, which pair into the 5 far lines through q. The same
  holds for Q₂ over {0,2}.
- On W₀₁ the classes by Q₁-neighbour are equitable for the far-far adjacency: 1 neighbour in the
  own class, 1 in each adjacent class of the 4-cycle, 2 in the opposite class (λ and μ with q).
- On W₀₁₂, the 24 far vertices avoiding edges 0, 1 and 2, every vertex has one neighbour q ∈ Q₁
  and one q′ ∈ Q₂. The number of vertices with a given pair (q, q′) is 1 if q and q′ contain the
  same point of edge 0, and 2 otherwise (Steps A and C4 at the point 0).
- Orbit level. The colour classes of S1 have Q-mass 3 on their own class and 2 on the other. For
  x over {0,1} and y over {0,2}, (U) at (x, y) gives 3 common B-neighbours, so on the 12 orbits
  over edge-pairs inside {3,4,5,6} each of the four colour combinations occurs 3 times.
- The one-point identities at every anchor (Steps A, B, B′, C4), and the λ/μ identity between W
  and N(L₀), INT of note 14 §6: A_W C = 2J − C(I + A_N).

TASK
Find a k = 14 obstruction for an edge of K-degree 2, or determine precisely why each candidate
fails.
1. Two-anchor system. Use the anchor points 0 (edge 0) and 2 (edge 1), and 4 (edge 2) if useful.
   Give joint options to the orbits avoiding the anchors' edges, recording Φ_0, Φ_2 (and Φ_4)
   and the letters at the kind-2 edge-pairs. Impose the consistency z ∈ Φ_p(v) ⟺ p ∈ Φ_z(v) and
   every exact one-point row at each anchor. Test GF(2) consistency and MILP feasibility as in
   note 14 §5.
2. Add the far-far adjacency on W₀₁₂: one variable per t-orbit of pairs, the INT rows, and the
   equitable counts above. Products of option and adjacency variables must be linearized by a
   case split that you state explicitly (for example on the joint letters of the 12 orbits up to
   the stabilizer of K ⊇ {01, 02}). Never drop such a row silently.
3. Positive control for every system: with a third kind-2 edge-pair {0,3}, the system must be
   inconsistent or infeasible (Theorem P′). A system that fails its control proves nothing.
4. If a certificate appears:
   - validate the encoding on the 363 controls (scripts/z2_nontwin_controls.py, data/controls/;
     cache from scripts/z2_q0_parity/q0_inv.py and q0_build.py);
   - rewrite it by hand as a counting argument;
   - re-check it with a second short script that imports none of the row builders;
   - then formalize it in the style of Conway/Z2Q0Deg3.lean.
5. A certificate that covers only some classes of (μ_0, ν̃_0), or only some K-types, is recorded
   as exactly that.
Every k-general identity you use must hold on all 363 control involutions; report the screen
counts. Every k = 14 step must fail on the controls (k = 22). A "k = 14" step that holds at
k = 22 is suspect.

RULES (binding)
- AGENTS.md §1-§3 and §5. Status words: hand-derived, EXPLORED, PENDING. PROVED only for a Lean
  theorem with 0 sorry and `#print axioms` ⊆ [propext, Quot.sound] ("PROVED (classical)" if
  Classical.choice appears). hZ2 stays PENDING unless a kernel proof reaches it.
- Python: numpy GF(2), SciPy HiGHS (milp/linprog). Run every job as a child of
  scripts/z2_q0_parity/run_child.py (nice 19, process-group kill at 280 s).
- Lean 4.33.1, no Mathlib in Conway/. Before any lake/lean command, check that no other lake or
  lean process runs. One target per `lake build`. Measure the physical footprint
  (proc_pid_rusage ri_phys_footprint, AGENTS.md §5) and stop at 2 GiB (3 GiB at most). No sorry,
  axiom, native_decide, by_cases, grind, Classical. Traps: AGENTS.md §5 and note 14 §3; kernel
  memory accumulates over the declarations of one file. Read `#print axioms`, not the source.
- No SAT solver on this Mac. No ssh, omarchy or /Volumes/Untitled. If a SAT run would decide
  something, write the CNF and ask. Never signal a process you did not start, in particular
  anything with cadical, kissat, drat-trim, lake or lean in its command line.
- Do not edit existing files. Do not commit. At the end, list what should be committed.

OUTPUTS (write only these)
- docs/hz2_paths/16_q0_kdeg2.md: what you tried, each identity with its proof and screen counts,
  the certificate or the precise obstacle, and the status of every claim. Sober style.
- scripts/z2_q0_kdeg2/** (new scripts).
- Only with a complete hand argument for K-degree 2, or for a stated sub-case:
  Conway/Z2Q0KDeg2.lean and Conway/TestZ2Q0KDeg2.lean, choice-free target, `#print axioms` lines
  kept, the exact axiom set in each docstring.

FINAL REPORT: what you found in one paragraph, the status of each claim, how to reproduce it,
and the files to commit.
````

## Prompt B: certified computation for the remaining K-types

````text
You are working on hZ2 (no automorphism of order 2 with exactly one fixed point) of the Conway
99-graph project. Target: a certified computational route for the K-types that the mathematics
has not excluded. That means CNFs exported by Lean with soundness proofs, split by the kind-2
graph K, with Lean-proved cuts and symmetry breaking, so that drat-trim-verified refutations
plus the Lean bridge give hZ2. This is engineering, not new mathematics. If a step needs a
mathematical idea, stop and report.

WHERE
- Worktree /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes,
  branch feat/hz2-cube-and-conquer. Work only there.
- Read first: AGENTS.md §1-§3, §4b, §5, §7 item 2;
  docs/hz2_paths/14_q0_kind2_saturation.md; 10_twin_count.md (cube split and runs);
  docs/hz2_paths/15_cnf_cuts.md and 16_q0_kdeg2.md if they exist.
- Lean to read: Conway/Z2CNF.lean (residual CNF `Cnf.cnfZ2`, soundness `Cnf.cnfZ2_eval`,
  `cnfZ2_sound` via `extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars)`, `Cnf.ext_x`);
  Conway/Z2Cases2.lean (`cnfZ2b`, `level2`); Conway/Z2TwinBridge.lean; Conway/Z2Cubes12.lean;
  Conway/Z2CubesLevel3.lean; Conway/CnfCube.lean (`unsat_of_cubes`); Conway/Z2Cases.lean
  (`relabel`, `rhoP`, `pullX`, kernel normalization tables such as `z_check`);
  Conway/Z2Q0Deg3.lean (`sB_oneK`, `noKDeg3`, relabelling lemmas `swap_data`, `pull0_data`,
  `K2_pull`); Conway/Z2Quotient.lean (`QuotientSystem`, `quotient_forward`).
- Python to read: scripts/z2_quotient_cnf.py (quotient encoder, EXPLORED).

STATE
- hZ2 iff no flip84-invariant residual has a kind-2 graph K (the edge-pairs c with K2 X c) of
  maximum degree at most 2. `Z2Q0Deg3.noInvolution_iff_kdeg2`, PROVED (choice-free).
- 15,796 labelled graphs K on the 7 edges have maximum degree ≤ 2, in 29 types (list below). The
  stabilizer of K in the relabelling group 2^7 ⋊ S7 has order 128 · |Aut(K)|.
- The even-quotient cube CNFs kc_*.cnf of 10_twin_count.md are Python encodings. Their verdicts
  are EXPLORED even when drat-trim verified them. The even quotient cannot see S, which
  Theorems P and P′ use.
- The residual CNF `Cnf.cnfZ2 n` (963,144 variables, 1,897,814 clauses) is exported by Lean with
  a soundness proof, and it contains S, because the residual determines S. Its partner-case split
  (Z2Cases, Z2Cases2: 12 subcases; cube trees of level 2 and 3) has bridges to hZ2 that are
  PROVED as implications. The refutations are PENDING; 12 h and 48 h runs timed out.
- Another agent may have added Conway/Z2CnfCuts.lean (Theorem P′ and S1 clauses on the residual
  variables, with `ka`, `kb`, `k2_iff`) and docs/hz2_paths/15_cnf_cuts.md. Reuse them. Do not
  edit them.

K-TYPES (number of kind-2 edge-pairs, type, |Aut(K)|; Pn is a path on n of the 7 edges, Cn a
cycle)
0 empty 5040; 1 P2 240; 2 P3 48; 2 P2+P2 48; 3 P3+P2 8; 3 P4 12; 3 3P2 48; 3 C3 144;
4 P5 4; 4 P4+P2 4; 4 P3+P3 8; 4 P3+2P2 16; 4 C3+P2 24; 4 C4 48; 5 P6 2; 5 P5+P2 4; 5 P4+P3 4;
5 C3+P3 12; 5 C4+P2 16; 5 C5 20; 5 C3+2P2 48; 6 P7 2; 6 C3+P4 12; 6 C6 12; 6 C4+P3 16;
6 C5+P2 20; 6 C3+C3 72; 7 C7 14; 7 C4+C3 48.
If docs/hz2_paths/16 excludes K-degree 2, only the first, second, fourth and seventh types
remain (empty, P2, P2+P2, 3P2).

PLAN
Phase 1 (Lean, required): the K-split residual CNF.
- For a labelled K (a list of edge-pairs), `cnfK K` consists of the residual clauses without the
  two partner units: the andClauses, flipClauses and counter blocks of cnfZ2, plus the units
  ¬x(y, y) and ¬x(y, flip84 y).
- Add the K-units, with ka c = xl (rep (lo c)) (rep (hi c)) and
  kb c = xl (rep (lo c)) (flip84 (rep (hi c))): [ka c] and [kb c] for c ∈ K, and [-ka c, -kb c]
  for c ∉ K.
- Add the S1 clauses for c ∈ K: exactly one of the four adjacencies of rep o to the far
  vertices over c, for every orbit o disjoint from c. With K fixed these are plain
  cardinality-one constraints, sound by `sB_oneK`.
- Prove `cnfK_sound : FlipConway X → (∀ c, K2 X c ↔ c ∈ K) → Satisfiable (cnfK K).2`, reusing
  the assignment and the proof of `Cnf.cnfZ2_eval`.
Phase 2 (Lean, required): canonicalization and the bridge.
- Prove that every FlipConway X whose K has maximum degree ≤ 2 relabels, by `Z2Cases.relabel`
  with a matching-preserving point permutation, to a FlipConway X′ whose K is exactly one of 29
  fixed canonical labelled forms. Kind 2 transports along relabellings as in `Z2Q0Deg3.K2_pull`;
  you need the transport of both K2 and ¬K2.
- Two options. (i) A kernel table over the 15,796 labelled K with one stored edge permutation
  each, split over several declarations and, if memory requires, several modules. (ii) A
  constructive normal form (walk the path and cycle components) proved correct by small kernel
  checks. Measure memory before you choose; kernel memory accumulates within one file.
- Then the bridge: hZ2 ⟸ (∀ K₀ in the canonical list, ¬ Satisfiable (cnfK K₀).2), PROVED as an
  implication.
Phase 3 (Lean, symmetry breaking; probably necessary for K = ∅ and small K):
- K = ∅. K = ∅ is invariant under every relabelling, and partner type 2 is impossible when
  K = ∅. So the existing normalization (Z2Cases, Z2Cases2 `level2`, the 12 subcases
  `remainingSubcases10`) applies unchanged: cnfZ2b on the 12 subcases plus the 21 clauses
  [-ka c, -kb c] is a valid route for K = ∅. Write its bridge first.
- Other K. Inside Stab(K), normalize the partner orbit of one far vertex with kernel-checked
  tables, as Z2Cases does, and split into subcases with a bridge.
Phase 4 (Lean, optional): an exporter of the full quotient CNF (Q and S, as
scripts/z2_quotient_cnf.py, about 3.3 · 10^5 variables), with soundness from FlipConway via
`quotient_forward`. Do it only if the CNFs of Phases 1-3 prove too large to solve, and state why.
Phase 5 (export):
- A root file Z2CnfKTxt.lean and one lakefile.toml `[[lean_exe]]` entry (name "z2cnfk"). It
  writes one DIMACS file per canonical K, and per subcase after Phase 3, into a directory outside
  the repo.
- Record the sha256 of every file and a rebuild recipe.
- Check the exporter against an independent Python mirror under scripts/z2_ktypes/ that rebuilds
  the same clauses from the definitions; the sha256 must be byte-identical, as was done for the
  level-3 cube exporter.
Phase 6 (solving): ONLY if the user explicitly authorizes omarchy in this conversation.
- Host `ssh antoniomachuca@100.124.116.26`. Work in a new dated directory
  ~/conway_kit/<name>_YYYYMMDD with provenance.txt (git commit, exporter command, sha256 of every
  input), and verify sha256 on both ends.
- Launch detached (setsid nohup) with a driver that writes status.log. CaDiCaL 2.1.3:
  ~/conway_kit/tools/cadical2/build/cadical. drat-trim: ~/conway_kit/tools/drat-trim/drat-trim,
  always with `-t`.
- omarchy has a reproducible single-bit RAM fault. A crashed run (rc 134 or 139) counts for
  nothing; rerun it. Count only `s UNSATISFIABLE` followed by drat-trim `s VERIFIED`, which is
  PROVED at CNF scope. Re-verify on the Mac only if the user allows it.
- Watch the disk: a DRAT file grows about 0.3 GB/h per run.
- Other sessions run cube jobs on omarchy. Kill only your own processes, with a bracketed
  pattern (pkill -f "[c]adical2/build/cadical .*<your dir>"), and read status.log rather than ps.
- Triage first without DRAT on a sample (K = ∅ subcases and the smallest-stabilizer types), then
  ask before spending DRAT disk.

RULES (binding)
- AGENTS.md §1-§3, §4b and §5. Status words as there. A refutation of a Python-encoded CNF is
  EXPLORED. Only a Lean-exported CNF with a proved soundness bridge plus drat-trim `s VERIFIED`
  counts.
- Lean 4.33.1, no Mathlib in Conway/. Before any lake/lean command, check that no other lake or
  lean process runs. One target per `lake build`. Physical footprint cap 2 GiB (3 GiB at most,
  once, with a note). Never build the root target `Conway` locally. No sorry, axiom,
  native_decide, by_cases, grind, Classical. Read `#print axioms`, not the source. Keep each
  `decide +kernel` small.
- Python only as a child of scripts/z2_q0_parity/run_child.py (280 s cap).
- No SAT solver or drat-trim on this Mac. Never signal a process you did not start.
- Edit only the one lakefile.toml entry; every other output is a new file. Do not edit
  Conway.lean: list the imports to add. Do not commit; list what should be committed.

OUTPUTS
- Conway/Z2CnfK.lean (cnfK, soundness, bridges); Conway/Z2KCanon*.lean (as many modules as
  memory requires); Conway/TestZ2CnfK.lean.
- Z2CnfKTxt.lean and its lakefile.toml entry.
- scripts/z2_ktypes/** (K-type enumeration, Python mirror, run drivers).
- docs/hz2_paths/17_ktype_cnfs.md: the construction, the Lean names with their axiom sets, CNF
  sizes and sha256, the run plan or the run results (status of each), and what is still PENDING.

FINAL REPORT: what is proved (with axiom sets), what is exported (files, sizes, sha256), what was
run and with which verdict, what remains, and the files to commit.
````

## Prompt C: K = ∅ (cube 0)

````text
You are working on hZ2 (no automorphism of order 2 with exactly one fixed point) of the Conway
99-graph project. Target: case K = ∅. Show that no flip84-invariant Conway residual has all 21
edge-pairs of kind at most 1 (no edge-pair c with K2 X c), or find a precise obstruction to every
candidate argument.
- By `Z2Q0Deg3.noInvolution_iff_kdeg2` (PROVED (choice-free)), hZ2 holds iff no residual has a
  kind-2 graph K of maximum degree ≤ 2.
- K = ∅ is the generic and most symmetric of the 29 remaining types (cube 0). Every method so far
  has failed on it, so a new idea is needed.
- Hand derivation comes first; computation only finds or checks certificates.

WHERE
- Worktree /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes,
  branch feat/hz2-cube-and-conquer. Work only there.
- Read first: AGENTS.md §1-§3, §5, §7 item 2; docs/hz2_paths/14_q0_kind2_saturation.md;
  13_q0_parity.md (unaudited; re-check what you use); 11_sparse_cubes.md §1-§3;
  10_twin_count.md; 09_twin_edges.md; 02_census.md; docs/hZ2_twin.md §2 (star maps);
  docs/hZ2_quotient.md.
- Closed routes, so you know why they failed: 03_star.md, 05_krein.md, 06_orthogonal.md,
  07_modular.md, 08_literature.md.
- Read docs/hz2_paths/16_q0_kdeg2.md if it exists.
- Lean: Conway/Z2Q0Deg3.lean, Conway/Z2NoTwinEdge.lean, Conway/Z2TwoTwin.lean,
  Conway/Z2Quotient*.lean.

KNOWN ABOUT K = ∅ (re-derive what you use; screen every k-general fact on the 363 controls)
- Every edge-pair has Q(o, mate o) ∈ {0, 1}. Orbit kinds are 1, 0a and 0b only, with
  B-signatures (8,2,0), (6,4,0) and (7,2,1) by Mq = 0, 1, 2 (02_census.md). 0b orbits come in mate
  pairs. All 21 partner pairs join different edge-pairs.
- The bits a(i→j) = [μ_{2i}(2j) = 2j+1] form an oriented graph (no 2-cycles). At each point p,
  the twin pairs of μ_p and those of ν̃_p lie on disjoint sets of edges.
  #{z : μ_p(z) = z′} = 2 · outdeg and #{z : ν̃_p(z) = z′} = 2 · indeg of the edge of p.
- Near-saturation (k = 14). For an edge-pair b with orbits o and mo, the 20 orbits over
  edge-pairs disjoint from b receive total mass 16 (Q_b = 0) or 18 (Q_b = 1), against 20 when b is
  of kind 2 (S1). The net defect is therefore 4 or 2. A mass of 2 or more on b occurs only at the
  partners of o and mo (if they are disjoint from b) and at double hitters. The double hitters'
  budget is Σ_w Q(w, o) Q(w, mo) = 2 − Q_b ((U) at (o, mo)).
- One-anchor vertex data: Steps A, B, B′, C4 (13_q0_parity.md, note 14). The k = 14 count
  Σ_{v ∈ W} ([s ∈ base v] + N_s(v)) = |W| = 60 holds for every edge s ≠ 0, and the one-point rows
  imply it.
- Line identities INT, CTC, SPEC, LINE, TW (note 14 §6) are k-general and constrain nothing at
  one line.

ALREADY FAILED FOR K = ∅ (do not repeat; all EXPLORED)
- Even quotient, cube 0: CaDiCaL and Kissat 24 h without a verdict. With S (full quotient):
  undecided at 200,000 conflicts. 175 lex-leader clauses: 1,000,000 conflicts. Block
  bipartiteness: same. The L-split: the first 15 subcubes were undecided at 20,000 conflicts. The
  partner split and the residual T0 run (4 h, s UNKNOWN) also gave nothing.
- Symmetric solutions: Z7 and F21 are UNSAT; the other groups gave no verdict
  (11_sparse_cubes.md §3.1).
- One-point systems: 13_q0_parity.md §4 (GF(2) consistent, LP feasible, per-vertex options);
  note 14 §5 (the full orbit-option system is consistent in one K = ∅ case).
- Global spectral, lattice, modular and Krein routes (paths 3, 5, 6, 7): consistent with every
  quotient system.

LEADS (the previous session's order of preference; others are welcome)
(a) Near-saturation with exact defect accounting. In Theorem P′ the per-orbit parity came from
    exact saturation at three edge-pairs. In K = ∅ every edge-pair is saturated up to a net
    defect of 4 or 2.
    - Look for a count (anchors, a triangle T, two points, or the far-far adjacency, as in note 16
      if it exists) whose per-orbit parity fails only on defect orbits.
    - Count those defect orbits exactly by another identity.
    - Test every candidate system by GF(2)/MILP, with a positive control: a configuration of
      Theorem P′ must be refuted.
(b) A global identity that forces a kind-2 edge-pair. That is an integer identity or inequality
    (traces, line counts, Krein or Cauchy-Schwarz, partner-graph counts) that fails when every
    Q_b ≤ 1. Written k-generally it must hold on all controls, and its k = 14 instance must
    contradict Q_b ≤ 1 for all b.
(c) Systematic orbit-canonical splitting. K = ∅ is invariant under the whole relabelling group
    (order 645,120).
    - Split on the star data at one edge, (μ_0, ν̃_0), up to the stabilizer of edge 0: at least
      10395² / 46080 ≈ 2,345 classes before the K = ∅ restriction (no common twin pair). Each
      class becomes a cube on the Lean-exported residual CNF with the 21 K = ∅ clauses.
    - Lean side: a normalization lemma with a kernel-checked table, in the style of
      Conway/Z2Cases.lean `z_check`, and a bridge through `ConwayCNF.unsat_of_cubes` or explicit
      case lists.
    - Solving only with the user's authorization (omarchy). Report class counts and triage
      verdicts as EXPLORED.
(d) Djematene's lattice route (the order-2 manuscript; docs/hz2_paths/08_literature.md), as an
    independent check only. It requires reimplementing private programs. Lowest priority; do not
    start it without the user's agreement.

METHOD REQUIREMENTS
- Every k-general identity you use must hold on all 363 control involutions
  (scripts/z2_nontwin_controls.py, data/controls/; cache from scripts/z2_q0_parity/q0_inv.py
  and q0_build.py). Report the screen counts. Every k = 14 step must fail on the controls (k = 22).
- No control has K = ∅ (each has a twin edge), so the hypothesis K = ∅ itself cannot be screened.
  State that next to every claim that uses it.
- Any computational certificate must be validated by an encoding audit on the controls, rewritten
  by hand as a counting argument, and re-checked by a second short script that imports none of
  the row builders.

RULES (binding)
- AGENTS.md §1-§3 and §5. Status words: hand-derived, EXPLORED, PENDING. PROVED only for a Lean
  theorem with 0 sorry and `#print axioms` ⊆ [propext, Quot.sound] ("PROVED (classical)" if
  Classical.choice appears). hZ2 stays PENDING unless a kernel proof reaches it.
- Python: numpy GF(2), SciPy HiGHS. Run every job as a child of scripts/z2_q0_parity/run_child.py
  (nice 19, process-group kill at 280 s).
- Lean 4.33.1, no Mathlib in Conway/. Before any lake/lean command, check that no other lake or
  lean process runs. One target per `lake build`. Physical footprint cap 2 GiB (3 GiB at most).
  No sorry, axiom, native_decide, by_cases, grind, Classical. Traps: AGENTS.md §5, note 14 §3.
- No SAT solver on this Mac. No ssh, omarchy or /Volumes/Untitled unless the user authorizes
  lead (c) runs. Then follow the omarchy rules: a dated run directory with provenance.txt;
  sha256 on both ends; setsid nohup with status.log; CaDiCaL 2.1.3; drat-trim with -t; only
  `s VERIFIED` counts because of the RAM fault; kill only your own processes with a bracketed
  pattern. Never signal a process you did not start.
- Do not edit existing files. Do not commit. At the end, list what should be committed.

OUTPUTS (write only these)
- docs/hz2_paths/18_q0_kempty.md: what you tried, each identity with its proof and screen counts,
  the certificate or the precise obstacle, and the status of every claim. Sober style.
- scripts/z2_q0_kempty/** (new scripts).
- Lean only for a complete hand argument (Conway/Z2Q0KEmpty.lean and
  Conway/TestZ2Q0KEmpty.lean), or for the normalization of lead (c) (Conway/Z2KEmptyNormal.lean
  and its test). Choice-free target, `#print axioms` lines kept, the exact axiom set in each
  docstring.

FINAL REPORT: what you found in one paragraph, the status of each claim, how to reproduce it,
and the files to commit.
````
