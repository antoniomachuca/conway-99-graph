# Note 69. The bucket/Farkas route of notes 66-68 is blocked; anchor partners and the parity law stay open

Date 2026-11-11/12. Branch `feat/aut-trivial-reduction`, nothing committed in these sessions.
Main session Opus 5.5, helpers Fable 5.1, Opus 5.5, Haiku and Sonnet subagents, and an external web-only
model run by Antonio. Every helper figure quoted here was rechecked by the main session unless the text
says otherwise.

hZ2: **PENDING**. No type of r00-r07 is removed. No Lean file was written. `Conway/Z2AnchorDemand.lean`
(X1, below) is untracked.

## Short answer

1. The Lean bridges of notes 66-68 reduce nothing. Their Farkas hypotheses are equivalent to
   `¬ ∃ Q S, QuotientSystem Q S` (§1).
2. There is an explicit linear-feasible point whose skeleton passes every filter of the note-67
   pipeline and whose bucket system is feasible (§2). A finite Step B whose leaves are bucket-system
   certificates is false as stated.
3. Two skeleton laws from (F) were found (𝓛₁, 𝓛₂), then three more (𝓛₃-𝓛₅). Each removes the point it
   was aimed at. The search then finds another point with a different partner type. No search with the
   laws ended INFEASIBLE (§3, §4).
4. A skeleton cube-and-conquer is not workable: about 10^63 classes up to symmetry (§5).
5. Anchor partners (an orbit whose partner shares one line with it): Lemmas A, B and C are hand proofs.
   Six small CNF cases are PROVED at CNF scope. The conjecture "anchor partner ⇒ {j, k} is a K-edge" is
   PENDING. Local models of its negation are SAT up to 9 orbits (§6).
6. Five rounds of short questions to the external model gave no usable result. Two elementary facts came
   out of the audit (§7).

## 1. The audit of notes 66-68

Source: `scratch/audit_20261111/AUDIT_FACTS.md` (facts F1-F13, with the Lean outputs in the same
directory).

- `ExtractSys.h_rows` is definitional. `sysB` is defined as A·x(S), and the `QuotientSystem` hypothesis
  is unused (F1).
- So (extractU, extractV) always satisfies the extracted system. `verifyFarkasBool` is false for every
  (Q, S) and every y. The hypotheses of `mk_extract_sys_closed`,
  `no_quotient_system_of_scan_farkas`, `no_quotient_system_of_bucket_farkas` and
  `no_quotient_system_of_integer_bucket_farkas` are each equivalent to `¬ ∃ Q S, QuotientSystem Q S`
  (F2, F3). These theorems are PROVED (choice-free) as implications, axioms [propext, Quot.sound], and
  they reduce nothing.
- The Step-B coverage tree of note 68 cannot verify. The branch b = 0 of any `split_012` tree is
  satisfiable with u = v = 0 (F5).
- The deficit table of note 66 comes from 4-5 witnesses per cell, not from the 1,741-witness corpus
  (F7). Only the 1,520 round-1 kills of note 67 carry a global integer certificate (F8). All corpus
  figures are EXPLORED and conditional on hypothesis (b) of note 65 (F9).

What the route still needs (F4, F5): a non-tautological row identity, with the demand b defined from the
non-Kneser entries of (Q, S) and proved equal to A·x(S), plus proved constraints on b strong enough to
exclude every realizable b. PENDING.

`Conway/Z2AnchorDemand.lean` (X1, untracked) proves `anchor_rows` and `anchor_count_sum`, so
0 ≤ anchorB ≤ 2. PROVED (choice-free) according to its header. It was not re-run for this note.

## 2. A linear-feasible point with a feasible bucket system

Sources: `scratch/x2_20261111/NOTE_DRAFT.md`, `sol_L0z7cleanKn.json`, `verify_relax.py`,
`gate0_pipeline.py`.

Call X linear-feasible if it satisfies the symmetry conditions, (I), and (F) only on the pairs
(y, flip y). CP-SAT (Z7-symmetric, every row with Q(o, co o) = 0, every partner Kneser) found such an X
in 8.4 s. The independent verifier gives:

- incidence violations 0, partner unique, all 42 partners Kneser, K = ∅ (type r00);
- at every anchor, M_a ∪ P_a is one 12-cycle;
- x(S) solves the Lean bucket system ⟨sysAu, sysAv, anchorB⟩ exactly (b histogram {0: 56, 1: 224, 2: 140});
- far-far (F) violations: 28 + 1008 + 1190 pairs. So X is not a residual.

The note-67 pipeline's own filters accept its skeleton: pattern, alive-A, alive-B, C1, C3, τ-Hall, T11
and T3 all pass, and the Phase-1 LP deficit is 0.0. EXPLORED. The statement "L2 is infeasible for every
L1-sound skeleton" is false according to the current state of the repository.

## 3. Laws from (F) on the skeleton, and the points that escape them

skel(y) is the set of the 4 anchor neighbours (M_a, P_a on both lines of y) and the 2 vertices of τ(y).

- 𝓛₁: |skel(y) ∩ skel(z)| + [z ∈ skel(y)] ≤ 2 − |y ∩ z| for all y ≠ z.
- 𝓛₂: on a pair where 𝓛₁ is an equality, X(y, x) = 0 for x ∈ skel(z) outside skel(y) ∪ {y}.
- 𝓛₃ (saturation exclusion): if sk(y, z) = 2 − |y ∩ z|, then X(c, y) + X(c, z) ≤ 1 for every
  c ∉ skel(y) ∩ skel(z), and X(y, z) = 0 unless z ∈ skel(y). Linear once the skeleton is fixed.
  Subsumes 𝓛₂.
- 𝓛₄, 𝓛₅: McCormick cuts of the "≤" half of (F)
  (`scratch/fable_c2_20261111/REPORT.md`, section A₂).

All five are hand derivations from (F). PENDING formalization.

Points (each rechecked by an independent script: 504 edges, degree 12, flip-invariant, (I) 0 violations,
(F) on (y, flip y) 0 violations):

| point | file | partners | laws satisfied | killed by | (F) violations |
|---|---|---|---|---|---|
| L0z7cleanKn | `x2_20261111/sol_L0z7cleanKn.json` | all Kneser | none of 𝓛₁, 𝓛₂ | 𝓛₁ (14 pairs) | 2226 |
| X₂ | `l12_search_20261111/sol_l12_b.json` | all Kneser, 28 orbits with Q(o, co o) = 1 | 𝓛₁, 𝓛₂ | 𝓛₃ (28 pairs) | 2212 |
| X₃ | `fable_c2_20261111/a2/X3_r1_z7.json` | all 84 co | 𝓛₁, 𝓛₂, 𝓛₃ | K-degree ≤ 2, or 𝓛₅ | 2324 |
| X₄ | `fable_c2_20261111/a2/X4_r3_z7_kdeg.json` | all 84 anchor, K = ∅ | 𝓛₁, 𝓛₂, 𝓛₃ | 𝓛₄ (168 pairs) | 1806 |

The pattern: each law removes the whole skeleton class of its target point, and the search moves to a
different partner type (Kneser, then all co, then all anchor). Points with Z7 symmetry are valid
counterexamples to a relaxation, not evidence that a residual exists.

## 4. Quadratic-level searches (all EXPLORED, all undecided)

| run | where | limit | result |
|---|---|---|---|
| CP-SAT L1, L4, with and without Z7 | Mac | 300-702 s | UNKNOWN (`x2_20261111/L1.log`, `L4*.log`) |
| CP-SAT + 𝓛₃, 𝓛₄, 𝓛₅ variants, Z7 | Mac | ~1200 s | UNKNOWN, except the SAT runs that produced X₃, X₄ |
| CNF R4 and R1 relaxations, CaDiCaL and Kissat | omarchy | 6 h each | UNKNOWN (rc 124), DRAT deleted |
| CP-SAT L4 without Z7 | omarchy | 21601 s | UNKNOWN, 363805 conflicts |

The omarchy results are recorded in `~/conway_kit/relax_cnf_20261111/status.log`. That log was read on
2026-11-12 at about 02:00. omarchy was unreachable when this note was written, so the log was not
re-read. A local copy of the run directory is `scratch/relax_cnf_20261111/`.

## 5. Skeleton cube-and-conquer

Source: `scratch/skelcube_20261111/REPORT.md`. Per anchor there are exactly 18,910,720 admissible
(M, P) pairs. The partner matchings number about 5.2 × 10^18 (importance-sampling estimate). In total
there are about 10^69 labelled skeletons, and at least about 10^63 up to the symmetry group Z₂ ≀ S₇.
Each cube is cheap (≤ 0.2 s on every skeleton measured). But the corpus is a seeded random sample with
no coverage argument, so no statement about unsampled skeletons follows. Not workable without a pruned,
certified enumeration. EXPLORED.

## 6. Anchor partners (problem C″)

Setting: o on lines {i, j}, w = τ(o) on {i, k}. D is the 12 orbits on pairs of the other four lines,
and c(x) = Q(o, x) + Q(w, x).

Elementary facts (hand-checked):

- Q(o, x) = Q(w, x) = 0 for every other orbit x meeting line i.
- Exactly one orbit w* has Q(o, w*) = Q(w, w*) = 1. For every other x, c(x) ≤ 1.
- Σ_{x ∈ D} Q(o, x) = 6 + a_o, where a_o counts edges from o to the two orbits on {j, k}.

Hand proofs, each rechecked line by line, all PENDING Lean:

- **Lemma A.** a_o = a_w = 0. The proof uses fact 5 on (G, o) and (G, w) for an orbit G on {j, k}, and
  counts the neighbours of g ∈ G in D.
- **Lemma B.** w* ∈ D. Consequently, on D one orbit u0 has cover 0, ten have cover 1, and w* has cover 2.
- **Lemma C.** For u ∈ u0: |N(u) ∩ (G ∪ G')| ≤ |N(u) ∩ w*|. The difference is the number of neighbours
  of u in uncovered orbits on {j, l} or {k, l}. Found by the Opus subagent and independently by the main
  session.
- **Lemma D.** Each point p outside lines i, j, k lies on exactly 2 + [p ∈ u0] − [p ∈ w*] of the 16
  vertices of the cover-1 orbits on {j, l}, {k, l}. Opus subagent; not rechecked line by line.
- **Identity (\*\*).** For x ≠ o, w, Σ_{z ≠ o, w} Q(x, z) c(z) = 8 − m(x, o) − m(x, w) − 3c(x). Summed
  over D it balances (198 = 198). Linear counting around (o, w) alone therefore cannot refute an anchor
  pair. Opus subagent; the balance was also found independently by the main session.

Where k = 14 enters: o and w each have 2m − 8 neighbours in D, with m lines. Σ_D c = 4m − 16 equals
|D| = (m − 3)(m − 4) only for m ∈ {4, 7}. At m = 11 (the k = 22 controls), 29 of the 56 D-orbits have
cover 0.

CNF cross-checks (Python encoding, 3 orbits, no Lean bridge; `scratch/fable_c2_20261111/`, DRAT kept in
`proofs/` there):

| instance | Kissat | drat-trim | status |
|---|---|---|---|
| LA3_2_4, LA3_2_5 (Lemma A) | UNSAT | `s VERIFIED` | PROVED (CNF scope) |
| LB3p_2_6, LB3p_3_6, LB3p_4_6, LB3p_5_6 (Lemma B) | UNSAT | `s VERIFIED` | PROVED (CNF scope) |
| LA3_3_4, LA3_3_5 | UNKNOWN at 900 s | | EXPLORED |

Controls (EXPLORED, `fable_c2_20261111/logs/fact8_controls.log`): anchor partners occur at k = 22 in Γ₃
(16 pairs per involution) and Γ₄ (24). All 432 + 1944 anchor pairs have {j, k} ∈ K. The stored BvLS
graph has no anchor partners. An earlier claim that it has them is false according to the current state
of the repository.

**Conjecture (PENDING).** If τ(o) = w is an anchor partner, with o on {i, j} and w on {i, k}, then
{j, k} is a K-edge. With K = ∅ this excludes anchor partners.

Evidence against a local proof (EXPLORED):

- Opus row ladder (`scratch/opus_c3_20261112/`; Kissat, 900 s per call). The negation Q(G, G') ≤ 1 is
  SAT on 4, 6, 7 and 8 orbits, and on 9 orbits with K free. With K = ∅ it is SAT on 8 orbits and UNKNOWN
  from 9 on. From 10 orbits up, the "yes" controls are UNKNOWN too. The global quotient runs (328,125
  vars) are UNKNOWN at 900 s. The main session rechecked four of the SAT models (R9s56_no, R8co_no,
  R8s35_no, R9s56_yes) with its own script: 0 violations.
- Configuration (b), τ(G) = ō (`scratch/step2_b_20261112/`). With vertex-level (I) and (F) on the rows of
  o, ō, w and G, CP-SAT finds models for both choices of G in 0.1-0.2 s. An independent checker reports 0
  violations. With all six orbits on {i, j, k} the result is SAT. Adding the 12 rows of D gives UNKNOWN
  at 1800 s.

Any proof of the conjecture must use the rows of at least 10 orbits at once, including rows of D.

## 7. External model rounds (2026-11-12)

Prompts: `scratch/x2_20261111/STEP1.md`, `STEP2.md`, `STEP3.md` (C″) and `PARITY_STEP1.md`,
`PARITY_STEP2.md` (PC2, the partner-cycle parity law of note 58). Short single-question prompts were
used because the full prompt `FRONTIER_PROMPT_R3_FULL.md` made the model produce many side statements.

| round | answer | audit |
|---|---|---|
| C″ 1 | table of five classes for τ(G), none excluded | row (d) wrong: w's line-j sum is 4, not 2 |
| C″ 2 | contradiction "by sign parity" | false: explicit 8-vertex model (§6) |
| C″ 3 | "needs 6 more rows" | unsupported; inconsistent about which rows |
| PC2 1 | S with \|S\| ≡ 21 − \|K\| | correct but carries no information: a weighting of each base's (x_a, x_c) |
| PC2 2 | "cannot", with a quantity W | quantity again defined base by base; no derivation |

Two correct by-products, hand-checked, PENDING Lean:

1. For each point p, X restricted to the 12 far vertices containing p is a perfect matching. Each of the
   60 other pairs of that set has exactly one common neighbour. This gives a bijection with the 60 far
   vertices that avoid the line of p.
2. If Q(o, P(M o)) ≥ 1 then Q(o, M o) = 0. Proof: the common neighbours of z and flip z (M o = {z, flip z})
   are exactly the two vertices of P(M o). If y ∈ o is adjacent to one of them, that vertex is a common
   neighbour of y and z and of y and flip z. Each of these pairs shares one point, so (F) forces
   X(y, z) = X(y, flip z) = 0.

Neither fact removes a K-type. PC2 stays PENDING.

## 8. What remains for hZ2

| item | status |
|---|---|
| r08-r28 (\|K\| ≥ 4) | PROVED (CNF scope), 21/29 cnfZ2K verified (earlier notes) |
| K-degree ≤ 2 | PROVED in Lean (Theorem P′, earlier notes; axiom set not re-read here) |
| r01-r07 (1 ≤ \|K\| ≤ 3) | PENDING |
| r00 (K = ∅): anchor partners (C″) | PENDING; needs ≥ 10-orbit arguments |
| r00: Kneser skeletons, coverage | PENDING; no law family with a uniform proof; enumeration infeasible |
| PC2 (would remove r00, r02, r03) | PENDING; no candidate (notes 58, 69) |

The Farkas/bucket route needs a non-tautological extraction and constraints on b that come from the
far-far (F) conditions. None exists. The local-model evidence says such constraints involve many orbits
at once.
