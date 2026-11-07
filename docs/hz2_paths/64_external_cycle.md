# Note 64. The external-consultation cycle: balance of round 1

Date: 2026-11-06/07. Session: Antonio's web consultation with an external research agent
(two prompts; round 1 processed here, round 2 with the corrected state prepared and
pending), handled by the advisory team by manual triage plus eleven machine campaigns
(`glm-max` subagents: filter1, filter2, sigfeas, auditc3, autopsya/b/c, leanthm,
spectaudit, cross34, fley-running). The repo was **read only** for the whole cycle
except this note, the module of §4, and prompt 49. No SAT solver ran on r00–r07 at any
point; the kill rule of note 63 stands. hZ2 is **PENDING**, unchanged throughout.

## 1. The exercise

Round 1 gave the consultant the self-contained statement of the isolated-line problem
(problem_K_ge_4.md, t-free form) with the k = 14 inputs (grid lemma), the control
honesty, the excluded methods (independence from Djematene's order-2 draft), and the
template: statement | exact input | k = 22 degradation | one falsification computation.
Everything returned was machine-checked: controls (double method), trace identities,
and exhaustive enumeration of the finite systems wherever possible.

## 2. Round-1 ledger (12 candidates + Theorem 1 + a final 3-attempt package)

| item | content | verdict |
|---|---|---|
| c1 | holonomy parity on t-invariant blocks | REFUTADO-EN-CONTROLES (σ = μ_e, π = ν̃_p: our objects); salvage: H5 (π preserves blocks, k-general) and **N1**: κ_e = 1 ⇒ β_e ≥ 1 (PENDING) |
| c2 | block coexistence across two anchors | refuted premise (line-law uniformity holds only on W); bound unspecified; his own MILP escapes; payoff (81/164 classes) not activated |
| c3 | "all t-edges touch N(a)" | = `alpha1_eq_14` + `X_self_flip` (PROVED): rediscovery; its audit lead died — the constraint was never missing from any historic system (auditc3, exact citations; no historic verdict changes) |
| c4 | monodromy commutator rigidity | subsumed by filter1's synthetic T3 (part B/C: under the inversion reading, every 2-cycle maps line→line: the parity tautology); "28 far t-orbits" wrong (30) |
| c5 | claw counts on independent triples | arithmetic correct (n₂+3n₃ = 6 etc.; his multiplicities of G were swapped: 3⁵⁴, (−4)⁴⁴); system 8-triplet PER TYPE: feasible in all 8 sparse types, kvec-blind: vacuous as pruning |
| c6 | Terwilliger Φ(V₋) ⊆ ker A₂ | his B₁₂B₁₂ᵀ formula wrong (11I − A₁ + J), conclusion right (12I₇); "kernel ≥ 7 of S" = `S g_i = 0` (PROVED): rediscovery |
| c7/c8 | signed spectral split; partner 21 C₄-pairs | his U₋ split {3¹⁷,(−4)³²} refuted by trace (tr(tA) = 14 = α₁): both sectors carry (3²⁷, (−4)²²); headline = `Z2Partner` (PROVED): rediscovery |
| c9/c10 | signed small system; mod-2 coupling Q⁺/Q⁻ | confirmed (with corrections): identity (A₂⁻)² + A₂⁻ = 12I − BᵀB = our `(S−3I)(S+4I) = −G` with G = BᵀB (42×42, diag 2, tr 84); his "(4)" = our (U) with BᵀB = M_q; the mod-4 pair constraint: verified exact and k-general, 0 violations in 4.2M ordered pairs (363 controls) |
| c11 | "Candidate 8" + revision: gauge-12, cross-μ | gauge-12 per anchor line CONFIRMED (12 orbits, 2 lines each, 6-line matching); spectrum again {0⁷, 3¹⁷, (−4)¹⁸} refuted: **S = {0⁷, 3²⁰, (−4)¹⁵}**; projector ranks (20,15) |
| c12 | τ-disjointness "iff" (2K₇ linking) | grid-pair claim confirmed; the disjointness claim NOT proven: the "partner = line-mate" configuration passes the λ/μ hand checks; refuted as k-general law by sigfeas (T10: fails 1,902/4,752 partner pairs on k = 22 controls); at isolated anchors reduces exactly to the F-law (§5) |
| Theorem 1 | exact spectral resolution of A₂⁻ | CONFIRMED (after his self-correction on the spot) and FORMALIZED (§4) |
| final package Attempts 1-3 | Kneser τ + anchor matchings + killer test | algebra verified by cross34 with one bug: his (Eq. Opp) inconsistent; consistent form: n_opp + τ_hit = 2 − P₁ − M_pair − X; killer test per type: **satisfiable in all 8 sparse types** (witnesses; (2,2,2) → 15 matchings-compositions, (6) → 64, (4,2) → 60); P_i a perfect matching everywhere: closed positively (two independent proofs), |P_i| = (m−1) − κ_i − f_i |

## 3. Bugs caught before they cost anything

His: the spectrum splits (17,18 → 20,15, by trace — twice), the G-multiplicities of
the ambient graph, the Eq. Opp (negative counts), the cross-identity factor (¼ → 2,
refuted on 4.28M cells), "28 orbits" (30), "prism" labels (partner squares, note 59 L1).
Mine, caught by the same pipeline: my "G_ii = 12" was `gram` (BBᵀ, 7×7), not the G of the
identity (42×42, diag 2); and one H1 control in the module audit prompted the standing
lesson (audit briefs must list the expected pre-existing untracked files).

## 4. What survived into the kernel

`Conway/Z2SignedSpectrum.lean` (PROVED (choice-free), axioms [propext, Quot.sound],
adversarially audited: APTO CON RESERVA, the reserves being foreign to the module):
g/gⁱ bookkeeping certified, G² = 12G (P_W projector), `S_on_g` (S g_i = 0 explicit),
ker(S) = W exactly (`ker_eq_twelve_span`, `ker_perp_zero`), tr(S³) = −420 (+ residual
form), with `gram`, `S_cubic`, tr S² = 420, tr S = 0 cited as already PROVED. The full
multiplicity resolution (0⁷, 3²⁰, (−4)¹⁵) stays conditional (count_b/count_c), honestly
declared: no dimension theory without Mathlib in Conway.*.

## 5. New leads born (the cycle's real yield)

- **The F-law** (f_i = 0 at isolated anchors, equivalently |P_i| = 6 ⟺ κ = f = 0, with
  |P_i| = (m−1) − κ_i − f_i PROVED-adjacent, 0 failures in 3,912 anchors): decides the
  consultant's iff, and with it whether the signed per-type system can be encoded soundly
  by the established bridge `noInvolution_of_noQuotient`. Campaign running
  (~/conway_scratch/fley_p58/).
- **The parity law κ + f ≡ m−1 (mod 2)**: screened, 0 failures in 3,912 anchors; if
  proved k-general it kills 794 stellar classes f-odd by re-enumeration.
- **N1**: κ_e = 1 ⇒ β_e ≥ 1 (the κ = 1 analogue of P1/P2, aimed at the 299 untwisted
  (5,1) classes).
- **The block↔star bridge**: the correspondence between the cycle decomposition of
  M_i ∪ P_i on the 12 orbits and the note-57 block widths: the missing soundness piece
  of the per-type matchings system.
- **The corrected equations**: (Eq. Same), (Eq. Opp-consistent), (Q² − S²) = 2·N_cross on
  4.28M cells, with the class counts (15/64/60 per pattern) of cross34.
- **K2⇒no-crossing** (autopsy_p51/candidates.md CAND-C1-2): Lean-ready instantiation over
  `block_of_K2` (PROVED): hours-days.

## 6. The solver decision served by the cycle

sigfeas GO/NO-GO: **NO-GO** conditional to reopening the SAT track today (the
relaxation without k = 14 rows is almost surely SAT: 363 controls + 82,160/82,160 τ
designs feasible); GO immediately to (i) formalizing the anchor book, (ii) the stellar
campaign on the F-law. That is the plan in motion; the NO-GO honors the signed kill
rule of note 63. Round 2 (PROMPT_EXPERT_ROUND2) is prepared for the consultant with all
corrections on the table.

## 7. Status

| Item | State |
|---|---|
| Z2SignedSpectrum.lean (15 theorems) | PROVED (choice-free), [propext, Quot.sound], audited |
| F-law, parity law | PENDING (campaign fley) |
| N1, bridge, K2-no-crossing | PENDING (prompt 49) |
| Consultant iff | refuted k-general; reduced exactly to the F-law at isolated anchors |
| per-type matchings system | verified, consistent in all 8 types; soundness pending the bridge |
| r00–r07, hZ2 | PENDING (unchanged) |

## 8. Evidence

Session scratch, machine-local by the project's convention: `~/conway_scratch/
{p52_expert, external_p53, signsys_p54, exaudit_p55, autopsy_p51, thm_p56, cross_p57,
fley_p58}`. The durable verdicts are in this note; the module is in the repo; the
wrapper stems for its builds are `scratch/p56_lean/` and `scratch/p56_audit/` of the
main checkout.
