# Plan to close hZ2 (written 2026-10-21)

hZ2 (`NoInvolutionOneFixed`) is the last hypothesis of `conway_aut_trivial_of_hZ2_hP11`
(ConwayLattice/GrandClassificationDisc.lean; hP11 is PROVED at CNF scope, hT6/hT27/hF3 are
superseded). Since 2026-11-24 it is the only hypothesis of `conway_aut_trivial_of_hZ2`
(ConwayLattice/GrandClassificationOrder11.lean): order 11 is excluded in the kernel
(`no_rowZeroSorted`, PROVED (choice-free); AGENTS.md §7). Status: **PENDING**. Closing it means proving that a Conway 99-graph has no
involution. That is open in the refereed literature: Cesarz–Woldar give |G| even ⇒ |G| | 6, and
with order 3 now excluded, Aut(G) ∈ {1, Z₂}.

## Where things stand

| Route | State | Evidence |
| --- | --- | --- |
| Level-2 CNFs (12 subcases) | no verdict | 12 h triage timeouts (AGENTS.md §7) |
| Level-3 cubes, semi-negative leaves | 432 / 432 **PROVED at CNF scope** | ~/conway_kit/z2_l3_20261021, CaDiCaL 2.1.3 (429) + Kissat (3), all drat-trim `s VERIFIED`, DRAT kept (.zst) |
| Level-3 cubes, positive leaves | **not feasible as is** | calibration: 0 of 8 sampled leaves finished in 2 h (6 timeouts, 2 crashes); 15,132 such leaves |
| Level-4 split of positive leaves | no gain | earlier probe: 0 / 24 in 120 s |
| Quotient system (42 orbits) | no refutation | four hand obstructions failed (docs/hZ2_quotient.md); `noTwin` killed case 2 |
| Djematene order-2 manuscript | not formalizable | needs Borcherds' 156-lattice classification and ~2.6·10⁷ uncertified search exclusions (its own §"Verification"); no mod-2 analogue of the order-3 discriminant (F₂ has one square class) |

Brute force at the current split needs > 30,000 core-hours with no guarantee. omarchy also
crashes solvers (heap corruption in CaDiCaL 1.9.5 and 2.1.3; suspected RAM).

## Track A — make the SAT leaves tractable (computational, certified)

Goal: a split where a random sample of positive leaves has median solve time ≤ 10 min.
Every experiment is EXPLORED; only drat-trim `s VERIFIED` leaves count.

1. **Measure the residual symmetry of a level-3 leaf** (Mac, Python, no solver). After fixing
   the partner orbits of y0…y3 the remaining matching-preserving relabellings of the 84 pairs
   are still a large group. Compute its order per subcase.
2. **Lean-proved symmetry breaking** in the style of `Z3Fixed3WSort.wClauses`: sort the free
   pairs by a key read off the fixed part, prove `exists_rep_sorted`, add aux-free pattern
   clauses, extend the cube bridge. Cost: 2–4 days of Lean.
3. **Structural cuts proved in Lean**: per-row consequences of the quotient (unique Q = 2 entry
   per row, `partner_kind`, the `noTwin` parity). Only cuts that unit-propagation does not
   already derive (check by a `cadical -n` propagation test per cut).
4. **Calibration loop**: 24 random positive leaves, 1 h cap, CaDiCaL 2.1.3 and Kissat. Go on
   to the full campaign only if ≥ 50 % finish. At most three iterations of steps 2–4.
5. **Campaign** (only after the gate): leaf CNF = Lean base + units, sha256-checked, DRAT,
   drat-trim with `-t`, crash ⇒ rerun with the other solver. Estimate from the calibration
   median before launching.

## Track B — find an argument (mathematical, may close hZ2 without search)

`noTwin` shows that a parity argument on the 42-orbit quotient can kill a whole case.

1. Extend the partner analysis (`Conway/Z2QuotientMate.lean`: type 1 / type 0 / mate rows) to
   counts of each type, and look for a parity or mod-3 / mod-7 contradiction in cases 1 and 0,
   as `noTwin` did for case 2. Test every candidate identity numerically on the positive
   controls (Paley(9), BvLS(243)) before trying to prove it.
2. Formalize, as necessary conditions only, the hand-proved upper chain of the order-2
   manuscript (§§2–5: frame of rank 22, det N = 7^k, min N* ≥ 8/7). It does not close hZ2 (the
   last step needs the 156-lattice classification), but the bound min N* ≥ 8/7 gives
   inequalities on short σ-odd vectors that may become SAT cuts for Track A.

## Housekeeping

- Stop the rest of the calibration (32 positive leaves queued, 2 h each): the answer is
  already clear. Needs your approval.
- Run memtest on omarchy at the next reboot (needs the LUKS password at the machine).
- Commit `proofs/` records for the 432 verified leaves (logs and sha256; the .drat.zst stay on
  omarchy, 3.4 GB).

## Decision points for the user

| Id | Question |
| --- | --- |
| H1 | Stop the remaining calibration jobs now? |
| H2 | Track A, Track B, or both in parallel (A uses omarchy, B uses the Mac)? |
| H3 | Accept a Mathlib-based (classical) proof for any new hZ2 lemma, as for hT6 and hF3? |

Realistic expectation: neither track has a guaranteed end. Track A succeeds only if symmetry
breaking brings the leaves into minutes; Track B needs a new idea of the `noTwin` kind.
