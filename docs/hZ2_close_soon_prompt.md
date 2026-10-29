# Prompt: K-degree 2, then a two-file calibration

Paste this whole file into a fresh agent. One agent, two tasks, in this order. hZ2 stays PENDING unless a kernel proof or a Lean-bridged DRAT refutation reaches it.

````text
You are working on hZ2 (no automorphism of order 2 with exactly one fixed point) of the Conway
99-graph project. Do two tasks and then stop.

Task 1. Find a k = 14 obstruction for a matching edge with exactly two kind-2 edge-pairs, or
write down why the two-anchor system and the far-far adjacency do not give one.
Task 2. After the three CaDiCaL jobs named below have exited on their own, calibrate two
Lean-exported cut CNFs on omarchy. No DRAT unless one of them finishes inside the cap.

WHERE
- Worktree /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes,
  branch feat/hz2-cube-and-conquer, at or after commit 2f3020a. Work only there. Do not push.
- The main checkout is on another branch and is dirty. Do not edit it.
- Read first, in this order: AGENTS.md §1-§3, §5, §7 item 2;
  docs/hz2_paths/14_q0_kind2_saturation.md (all of it);
  docs/hz2_paths/15_cnf_cuts.md;
  Conway/Z2Q0Deg3.lean;
  docs/hz2_paths/11_sparse_cubes.md §1-§2;
  docs/hz2_paths/13_q0_parity.md §2-§3 (unaudited; re-derive what you use).
- Do not follow docs/hZ2_next_prompts.md. Its Prompt B (a new K-split exporter) and Prompt C
  (a search for a new idea on K = ∅) are out of scope.

STATE
- S1 (`Z2Q0Deg3.sB_oneK`), Theorem P′ (`Z2Q0Deg3.noKDeg3`) and the reduction
  `Z2Q0Deg3.noInvolution_iff_kdeg2` are PROVED (choice-free), axioms [propext, Quot.sound].
  hZ2 holds iff no flip84-invariant Conway residual has a kind-2 graph K of maximum degree
  at most 2. This is a reduction. hZ2 is PENDING.
- Of the 20 open q0 cubes, eight no longer need a refutation for hZ2: 901, 958, 993, 994,
  998, 999, 1005, 1006. Twelve graph types remain: 0 (empty), 1009 (one edge), 1002 (two
  disjoint edges), 1008 (a path of length 2), 897 (three disjoint edges), 985 (a path of
  length 2 plus an edge), 1004 (a path of length 3), 1007 (a triangle), 899 (a path of
  length 3 plus an edge), 951 (two paths of length 2), 989 (a path of length 4), 278 (a
  path of length 2 plus two edges). An edge of K-degree 2 occurs in 25 of the 29 remaining
  types. Excluding it would leave four matchings: empty, one edge, two edges, three edges.
- Note 14 §5 already ran the one-anchor system at K-degree 2. It is consistent modulo 2.
  Do not repeat it. The note says the next system is a second anchor together with the
  far-far adjacency A_W. For K = ∅ there is no S1 input. Do not start a theory of K = ∅.
- Conway/Z2CnfCuts.lean exports `cnfZ2bc` for the twelve residual subcases
  `remainingSubcases10`, with 3,080 proved cut clauses (140 from Theorem P′, 2,940 from S1).
  `cnfZ2bc_sound` and the bridges `noInvolution_of_cnf12_cut`, `noInvolution_of_cubes12_cut`
  and `noInvolution_of_cubes_level3_cut` are PROVED (choice-free) as implications. No solver
  has seen these files. The uncut `cnfZ2b` files timed out at 12 h with no verdict.
- The even-quotient files `kc_*.cnf` come from the Python encoder. A drat-trim-verified
  refutation of one of them is PROVED at CNF scope (cube 989, 2026-10-25), but the encoder has
  no Lean bridge, so it is not a proof of hZ2. Do not run them. Do not treat the omarchy DRAT
  of cube 278 or 989 as a proof of hZ2.

OMARCHY, AS OF 2026-10-23 18:22 (UTC+2). RE-CHECK. DO NOT TRUST THIS LIST.
Host `ssh antoniomachuca@100.124.116.26`. Three CaDiCaL 2.1.3 processes were in
~/conway_kit/z2_twincount_20261022/long, each under `timeout -k 20 86400`, elapsed 23 h 52 min:
- pid 2060394, kc_1005_cad.cnf (cube 1005; Theorem P′ already removes it)
- pid 2060401, kc_0899_cad.cnf (cube 899; still one of the twelve)
- pid 2060404, kc_0901_cad.cnf (cube 901; Theorem P′ already removes it)
Cube 0 had already ended: CaDiCaL `c UNKNOWN`, Kissat SIGTERM after 23 h 18 min. No verdict.
Do not signal, renice, or kill any of these, or any other cadical, kissat, drat-trim, lake,
or lean process you did not start. Let the three hit their own cap. Do not restart 1005,
901, 899, or 0. Do not queue any other `kc_*.cnf`.

TASK 1 (local, start immediately)
Hand derivation first. Computation only searches for or checks a certificate.
Anchor edge 0 with kind-2 edge-pairs {0,1} and {0,2}, and no other kind-2 edge-pair through
edge 0. Use anchors 0 and 2, and 4 if it helps. Record joint options (Φ at each anchor, letters
at the kind-2 edge-pairs) for orbits that avoid the anchors' edges. Impose
z ∈ Φ_p(v) iff p ∈ Φ_z(v), and every exact one-point row at each anchor. Add the far-far
adjacency on the vertices that avoid edges 0, 1 and 2. State the linearization of every
product of an option variable and an adjacency variable. Do not drop a row silently.
Build the system as in note 14 §5 (numpy GF(2), SciPy HiGHS). Positive control: the same
system with a third kind-2 edge-pair {0,3} must be inconsistent or infeasible, because
Theorem P′ says so. A system that passes a configuration Theorem P′ forbids proves nothing.
Every k-general identity you use must hold on all 363 control involutions
(scripts/z2_nontwin_controls.py, data/controls/, cache from scripts/z2_q0_parity/q0_inv.py
and q0_build.py). Report the counts. Every k = 14 step must fail on the controls, which have
k = 22. Screen the controls before you rely on an identity.
If a certificate appears, rewrite it by hand as a count, re-check it with a second short
script that imports none of the row builders, and only then formalize it in the style of
Conway/Z2Q0Deg3.lean. A certificate for some star classes, or some K-types, is recorded as
exactly that.
If the controlled system stays consistent or feasible, write the obstacle in the same detail
as note 14 §5 and stop Task 1. Do not invent a third anchor, a new spectral identity, or a
case split on K = ∅ in order to keep going.

TASK 2 (omarchy, only after the three jobs above are gone)
1. On omarchy, `ps` for cadical, kissat, parafrost and drat-trim. If any of kc_1005_cad,
   kc_0899_cad or kc_0901_cad is still running, do not launch. Finish Task 1 and check again.
   Do not wait in a loop.
2. On the Mac, export with `lake exe z2cnfcut` into a directory outside the repo. Rebuild
   each of the two files below from the base `z2cnf2` file plus `cut_tail.cnf`, as note 15
   says, and match the sha256 in that note. The two files are `Z2_c1_s3_cut.cnf` and
   `Z2_c0_s2_cut.cnf` (`p cnf 963144 1900896`). If the sha256 differs, stop and report.
3. Copy them to a new directory ~/conway_kit/z2_cutcal_20261023/ with provenance.txt (git
   commit, the export command, both sha256 values). Check the sha256 again on omarchy.
4. Run both with CaDiCaL 2.1.3 at ~/conway_kit/tools/cadical2/build/cadical, no DRAT, nice 10,
   detached (`setsid nohup`), cap 6 hours, a driver that writes status.log. One core each.
5. At 6 hours, if neither log contains `s UNSATISFIABLE` or `s SATISFIABLE`, stop. Record the
   conflict counts. Do not extend the cap. Do not start the other ten cut files. Do not start
   DRAT.
6. If one file finishes with `s UNSATISFIABLE` inside the cap, rerun that file only, with
   DRAT. Before writing the proof, check free disk. If less than 40 GB is free, do not write
   DRAT. Report and stop. drat-trim is ~/conway_kit/tools/drat-trim/drat-trim, always with
   `-t`. A crash (rc 134 or 139) counts for nothing. omarchy has a single-bit RAM fault, so
   an omarchy DRAT is PROVED at CNF scope only after `s VERIFIED`, and it should be re-checked
   on the Mac before anyone treats it as settled. A `s SATISFIABLE` is a satisfying assignment
   of that file. Check it against `cnfZ2bc_sound` before calling it a residual.
7. Kill only a process you started, and only with a bracketed pattern that names
   z2_cutcal_20261023. Read status.log rather than killing from a process list.

RULES
- AGENTS.md §1-§3 and §5. Status words only: PROVED (choice-free) if the axiom set is a subset
  of [propext, Quot.sound], PROVED (classical) if Classical.choice appears, PROVED at CNF scope
  only for `s UNSATISFIABLE` plus drat-trim `s VERIFIED` on a Lean-exported CNF with a proved
  bridge, COMPILED, EXPLORED, PENDING. A Python-CNF verdict is EXPLORED.
- Python only as a child of scripts/z2_q0_parity/run_child.py, budget at most 280 s, nice 19.
- Lean 4.33.1, no Mathlib in Conway/. Before any lake or lean command, check that no other
  lake or lean process is running. One target per `lake build`. Never build the root target
  `Conway`. Physical footprint cap 2048 MiB, measured with proc_pid_rusage ri_phys_footprint,
  not RSS. One run may use 3072 MiB, and the report must say so. No sorry, axiom,
  native_decide, by_cases, grind, or Classical. `omega` with a negated conjunction or an iff
  in context pulls Classical.choice. Read `#print axioms`, not the source.
- No SAT solver and no drat-trim on this Mac.
- Do not edit Conway/Z2CnfCuts.lean, Conway/TestZ2CnfCuts.lean, Conway/Z2Q0Deg3.lean,
  Conway/GrandClassification.lean, AGENTS.md, README.md, lakefile.toml, or
  docs/hz2_paths/15_cnf_cuts.md. Do not edit docs/hz2_paths/10_twin_count.md (another session).
  Do not stage docs/hZ2_next_prompts.md or the untracked 13_q0_parity files. Do not commit.

OUTPUTS
- docs/hz2_paths/16_q0_kdeg2.md. What you tried, each identity with its proof and screen
  counts, the certificate or the obstacle, and a status for every claim.
- scripts/z2_q0_kdeg2/ for new scripts.
- Lean files only if Task 1 produced a complete hand argument: Conway/Z2Q0KDeg2.lean and
  Conway/TestZ2Q0KDeg2.lean, with `#print axioms` lines and the axiom set in each docstring.
- For Task 2, append a short section to note 16, or write docs/hz2_paths/16_cut_calibration.md
  if note 16 is already long. Include the two sha256 values, the cap, the verdict or the
  conflict count at 6 hours, and the drat-trim line if you ran it.

FINAL REPORT
One paragraph on Task 1, one on Task 2. Status of each claim. Commands to reproduce. Files
that should be committed, listed by path. hZ2 is still PENDING unless you have a kernel
theorem or a `s VERIFIED` line on one of the two cut files.
````
