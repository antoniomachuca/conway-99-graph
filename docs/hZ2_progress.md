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

## 2026-10-18 kernel exclusion of the six elementary configurations

Implementing commit: `c74b17d`.

PROVED (choice-free), axioms [propext, Quot.sound]:
`pairAt_symm`, `pairAt_unique`, `pairAt_not_self`, `pairAt_right_orbit`,
`pairAt_no_reuse`, `subcase_excluded_of_reuse`, `elementary_subcase_excluded`,
`subcase_excluded_of_remaining_cnf`, and `noInvolution_of_cnf17`.
Source: `Conway/Z2PartnerStructure.lean:15-216`.

PROVED (choice-free), axioms [propext]: `elementary_check` and
`remainingSubcases_length`. Both use `decide +kernel`. The latter checks that
exactly 17 of the 23 original configurations survive the reuse test.

The partner relation is symmetric and unique up to `flip84`. If the orbits
of u and v are partners, a third orbit cannot have either as its partner.
This excludes configurations c2_s0, c2_s1, c1_s0, c1_s2, c0_s0, c0_s44
without using a SAT refutation as a premise.

The conclusion concerns graph configurations. Soundness of the encoder alone
does not turn these graph exclusions into kernel proofs of CNF unsatisfiability.
The external certificates keep their separate CNF scope.

Validation: `lake build Conway.Z2PartnerStructure` exited 0 on October 18 at
08:38 UTC. All eleven axiom reports match the sets above. The serial wrapper
retained the build log and physical-footprint metadata under
`scratch/hz2_team_audit/feat-hz2-reductions_1792312696182888000` in the original
workspace. Independent review is assigned to Track F.

The 17 remaining CNF refutations and hZ2 are PENDING.

The integration also exposes `Z2RemainingCnfUnsat` and
`noInvolutionOneFixed_of_cnf17` in GrandClassification. The latter is PROVED
(choice-free), axioms [propext, Quot.sound], as an implication. The targeted
GrandClassification build and `lake env lean -M2048 -j1 Conway.lean` both exited 0.
Their retained logs are `scratch/grand_build.log` and `scratch/root_check.log`
in the integration worktree.

Integration commit `9d164cc` also passed all nine tests in
`tests/test_grand_classification_axioms.py`. Evidence:
`scratch/grand_axiom_test.log` (exit 0, October 18 at 08:44 UTC).

## 2026-10-18 composition of graph exclusions

Implementing commit: `cfc2ed5`.

PROVED (choice-free), axioms [propext, Quot.sound], as an implication:
`Z2Block.noInvolution_of_subcase_exclusions`. This theorem accepts exclusions of
the 23 normalized graph configurations. It allows a third-level normal form to
replace a parent configuration without requiring a proof that the parent CNF has
no spurious satisfying assignments. `noInvolution_of_cnf17` is now a corollary
with its original statement and axiom set.

Validation: `lake build Conway.Z2PartnerStructure` exited 0; both bridge axiom
reports are [propext, Quot.sound]. Evidence:
`scratch/partner_interface_build.log` in the integration worktree.
