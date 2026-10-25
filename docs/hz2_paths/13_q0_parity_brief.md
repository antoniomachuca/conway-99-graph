# Path 13 brief. q0 parity search

Date: 2026-10-23. Coordinator brief. hZ2 is **PENDING**. This file is a task description, not a result.

## Target

Case q0 of `Matrix99.Z2NoTwinEdge.noInvolution_iff_q0` (PROVED, choice-free, axioms [propext, Quot.sound]): hZ2 holds if and only if no flip84-invariant Conway residual has all seven matching edges non-twin. Theorem P (`noTwinEdge`) already excludes a twin edge. The remaining statement is q0.

Look for a parity obstruction in the vertex-level equations, by the method that produced Theorem P (docs/hz2_paths/11_sparse_cubes.md §1, "How it was found"). Hand derivation is the goal. Computation only finds and checks certificates.

A success is a count, valid for every flip84-invariant Conway residual in which no matching edge is twin, that is odd by one evaluation and even by another. A dependence that kills one cube, or one kind pattern, is recorded as that and is not called a proof of q0.

## Method, as it worked for Theorem P

`scripts/z2_sparse_core854.py` encodes one 0/1 option per orbit: the ordered pair (Φ(v), Φ(tv)), 96 options, 2,880 variables, under the twin-edge hypothesis (Step 4: the bases of v, Φ(v), Ψ(v) partition the other six edges). Rows: one option per orbit, C1, C4, BAL. `scripts/z2_sparse_gf2_854.py` row-reduces modulo 2. The certificate that became Theorem P is 45 rows whose sum has even coefficients and right-hand side 39. Mod 2, the BAL rows are Step 3. C4 is not used. The written proof is Steps 1–7 of 11_sparse_cubes.md §1, now `noTwinEdge` in Conway/Z2NoTwinEdge.lean.

q0 does not have Step 4. No edge is twin, so μ_p = t and ν̃_p = t are not assumptions. The k = 14 input has to enter somewhere else. At k = 22 the same vertex-level facts that do not use Step 4 hold on the controls, so a system with only those facts is expected to be consistent. Say so if that is what you find. A consistent relaxation is not evidence that a residual exists.

## What is already known and should not be re-derived

- Star maps: docs/hZ2_twin.md §2. μ_p is a fixed-point-free involution of the 12 points opposite p. ν̃_p = t ∘ β_p is a fixed-point-free involution. Edge i is twin iff μ_p = ν̃_p = t at both of its points.
- Incidence: `Z2Quotient.incidence`. For a point b and a far vertex y, the number of neighbours of y through b, plus [b ∈ y], plus [b' ∈ y], is 2.
- Quotient equations (U), (Ue), row, in Conway/Z2Quotient.lean. (Ue) at an edge is the mass 4. For a twin edge, m − 3 = 4 forces the 1-factor. For a non-twin edge the mass 4 can split across bases of kind 0, 1, and 2.
- Section 3 of 11_sparse_cubes.md records q0 attempts that did not exclude the case: symmetric even-quotient probes, (R2), the alternating −4-eigenvector, far lines. Do not repeat those searches. The even quotient does not see Φ. The new system has to.

## Search order

1. Reproduce the known Theorem P certificate with the existing script. One command, under a minute. This is a reproduction, not a new theorem. Record the rank line and the certificate size.
2. Build the smallest vertex-level row system that uses a k = 14 identity and does not assume a twin edge. Incidence, λ = 1, μ = 2, flip invariance, and the vertex-level form of the mass-4 count are the starting equations. The q0 hypothesis (every edge fails to be twin) may be used. It is an existential statement per edge, so a uniform count is worth more than a split into the 20 open cubes.
3. If the option set would exceed about 20,000 variables, do not run a dense elimination. Aggregate, or fix one triangle the way Theorem P fixed T = {1, 2, 3}, or case on the kind pattern of a single edge, and say which case the certificate covers.
4. If the rows are inconsistent modulo 2, extract the support: which rows, which right-hand side, the sum of coefficients even, the right-hand side odd. Rewrite that dependence as a counting argument in the style of Steps 5–7. Re-check the sum in a second, short script that does not import the row builder.
5. If the rows are consistent, say which equations were included and stop. Do not add SAT encodings of the 20 cubes.

## Computation limits

numpy over GF(2), or a small SciPy HiGHS `milp`, or a small pysat call. Each run under 5 minutes, in a child process you created, with a hard kill of that child only at 280 seconds. `nice 19`. pysat's CaDiCaL has ignored interrupts here before; kill the process group you started, never by process name.

Do not start CaDiCaL, Kissat, or drat-trim. Do not signal, renice, or write to any process whose command contains cadical, kissat, drat-trim, lake, or lean. A `lake build Conway.Z2TwoTwin` chain is already running in this worktree. Do not run lake. Do not read or write `/Volumes/Untitled`. Do not ssh. Do not commit. Do not edit existing Lean files or existing scripts. New scripts go in `scripts/z2_q0_parity/`.

## Files, one writer each

| role | writes |
|---|---|
| Researcher (OpenCode, Qwen 3.8 Max) | `docs/hz2_paths/13_q0_parity.md`, `scripts/z2_q0_parity/**` |
| Auditor (Cursor) | `docs/hz2_paths/13_q0_parity_audit.md` |
| Lean (Cursor) | `docs/hz2_paths/13_q0_parity_lean_interface.md`. A new Lean file only if the research note contains a complete hand argument and the audit does not reject it, and only while no `lake` process is running. No `sorry`. If the argument is not complete, do not create a Lean file. |

Status words: hand-derived, EXPLORED, PENDING. Do not write PROVED. hZ2 stays PENDING until a kernel proof exists, which is not this brief.

## Open cubes, for orientation only

After Theorem P the notes list 20 q0 cubes: 0, 278, 897, 899, 901, 951, 958, 985, 989, 993, 994, 998, 999, 1002, 1004, 1005, 1006, 1007, 1008, 1009. Some of those have later solver activity. Do not inspect solver logs on the portable disk, and do not treat a cube list as the theorem.
