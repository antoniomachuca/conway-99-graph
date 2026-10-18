# hZ2 progress

The mission remains to exclude involutions or reduce the remaining cases with
kernel-checked implications and audited CNF certificates. hZ2 is PENDING.

## 2026-10-18 baseline and plan

Baseline commit: `3c9c665422f5b08e91079945bb076d645e4bf2df`.
Integration branch: `feat/hz2-reductions`. Each track has a separate worktree.
The machine clock and remote logs give October 18; the original brief was dated
October 17.

The statement that the 17 unresolved second-level cases are still running is
outdated. The claim is false according to the current state of the repository.
The remote status log records three 12-hour timeouts, three interrupted cases,
and a paused queue. These runs are EXPLORED. No new level-2 case has been
certified beyond the six in `proofs/z2_cases/audit_manifest.json`.

The baseline also contains `Conway/Z2Cube.lean`. A later timing sample has a
verified refutation of its all-negative partner leaf `A2_0037`; Track A will
check the exported formula, hashes, verdicts, and core before recording it.
The parent subcase remains PENDING.

The user supplied the design and authorized these independent tracks:

| Track | Deliverable | Verification |
|---|---|---|
| A | Capture current remote status and every completed certificate; inspect cores | Lean-export hash, UNSAT log, VERIFIED log, DRAT hash, core audit |
| B | Stabilizer normalization for the three timed-out subcases | Kernel table checks, graph-to-CNF soundness, exported CNF hashes |
| C | A precise answer or remaining lemma for the twin question | Independent derivation and both positive controls; axioms for any Lean result |
| D | Incidence counts and 42-orbit equations U and Ue | Lean kernel checks and exact axiom sets |
| E | Page-specific audit of involution constraints and published searches | Source pages and comparison with current Lean statements |
| F | Independent review of statements, assumptions, axioms, and controls | Recheck changes and report any mismatch before integration |
| Lead | Partner reciprocity, uniqueness, and exclusion of the six elementary configurations | Kernel checks; then integrate reviewed commits and load Conway.lean |

All Lean jobs share a serial lock and use the existing physical-footprint
monitor with a 2 GiB limit. Existing remote searches are left under their
current owner. New CNFs will be prepared with provenance before any launch.

Milestone entries below will record the claim, operational state, evidence,
and implementing commit. A reduction is not a refutation of its hypotheses.
