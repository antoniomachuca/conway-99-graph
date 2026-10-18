# The twin question of hZ2 (Track C)

Date: 2026-10-18. Branch `feat/hz2-twin`. Scope: the star involutions μ_p, ν̃_p of
docs/hZ2_block_analysis.md §7b and §7c, the twin property, and its place in hZ2.

Result in one line: the twin property is impossible. No flip84-invariant Conway residual is
twin (`Z2NoTwin.noTwin`, PROVED, choice-free). So "all star maps are the twin" holds only
vacuously, and hZ2 is equivalent to the emptiness of cases 1 and 0 of the three-case split.
Cases 1 and 0 remain PENDING.

## 1. Status table

| statement | file:line | state | axioms |
|---|---|---|---|
| `twin_iff_no_case10`: (∀ X, FlipConway X → Twin X) ↔ cases 1 and 0 empty | Conway/Z2Twin.lean:298 | PROVED (choice-free) | [propext, Quot.sound] |
| `twin_iff_case2_all`: same ↔ (∀ X, FlipConway X → PartnerAt X cn2) | Conway/Z2Twin.lean:310 | PROVED (choice-free) | [propext, Quot.sound] |
| `noInvolution_iff_twin_split`: hZ2 ↔ case 1 empty ∧ case 0 empty ∧ no twin residual | Conway/Z2Twin.lean:330 | PROVED (choice-free) | [propext, Quot.sound] |
| `cnfZ2T_sound`, `noInvolution_of_cnf_twin` | Conway/Z2Twin.lean:355, 378 | PROVED (choice-free), implication only | [propext, Quot.sound] |
| `no_twin`, `noTwin`: no residual X with FlipConway X ∧ Twin X | Conway/Z2NoTwin.lean:631, 661 | PROVED (choice-free) | [propext, Quot.sound] |
| `twin_iff_noResidual`: (∀ X, FlipConway X → Twin X) ↔ ¬∃ X, FlipConway X | Conway/Z2NoTwin.lean:667 | PROVED (choice-free) | [propext, Quot.sound] |
| `noInvolution_iff_case10`: hZ2 ↔ case 1 empty ∧ case 0 empty | Conway/Z2NoTwin.lean:673 | PROVED (choice-free) | [propext, Quot.sound] |
| `noInvolution_of_cnf10`: refuting the 16 level-2 CNFs of cases 1 and 0 proves hZ2 | Conway/Z2NoTwin.lean:684 | PROVED (choice-free), implication only | [propext, Quot.sound] |
| star-map identities of §2, edge-regularity reformulation of §3 | this file | hand-derived; EXPLORED on both controls | n/a |
| abelian Cayley graphs with λ = 1 have exponent 3 (§4) | this file | hand-derived | n/a |
| case 1 empty, case 0 empty | | PENDING | |

Every theorem in both Lean files carries its axiom set in its docstring and has a
`#print axioms` line. In Conway/Z2NoTwin.lean the sets are [propext, Quot.sound] except
`pair_check`, `meet_false_e1`, `sum21` ([propext]) and `ff` (no axioms). No `sorry`,
`native_decide` or project axiom.

Checks (shared serial wrapper, logs in the original workspace under scratch/hz2_team_audit):
- `lake env lean -M2048 -j1 Conway/Z2Twin.lean`: stem feat-hz2-twin_1792319511513307000,
  rc 0, 10.1 s, peak 0.99 GB.
- `lake build Conway.Z2Quotient`, `lake build Conway.Z2Twin`: stems
  feat-hz2-twin_1792320231028747000 and feat-hz2-twin_1792320424681618000, rc 0.
- `lake build Conway.Z2NoTwin`: stem feat-hz2-twin_1792320766225291000, rc 0, 52 axiom lines.
- Final gate after the last Z2Twin.lean header edit: `lake env lean` on Conway/Z2Twin.lean
  (stem feat-hz2-twin_1792320908891289000) and `lake build Conway.Z2NoTwin`
  (stem feat-hz2-twin_1792320929034817000), both rc 0.
- `python3 -I scripts/z2_twin_controls.py`: all checks pass on Paley(9) and BvLS(243).

Conway/Z2NoTwin.lean imports Conway/Z2Quotient.lean from Track D at commit cb86f80 (merged
into this branch as 181cdcd, file unchanged). The root module Conway.lean does not import
either file yet; that is an integration step for the lead.

## 2. The star maps, re-derived

Notation as in docs/hZ2_block_analysis.md: a is the fixed vertex, N = N(a) has 14 points in
7 matching edges, p′ is the twin of p, t is the twin map, Δ is the set of 84 far vertices,
y = {p, u} is the far vertex whose two neighbours in N are p and u, τ = flip84. Let
N_p = N \ {p, p′} (12 points).

**μ_p.** The neighbours of p are a, p′ and the 12 far vertices {p, v}, v ∈ N_p. Fix
y = {p, u}. The edge p ~ y lies in exactly one triangle (λ = 1). The third vertex is not a
(a ≁ y) and not p′ (p′ ∉ {p, u}), so it is {p, μ_p(u)} for a unique μ_p(u) ∈ N_p. Since
adjacency is symmetric and y ≁ y, μ_p is a fixed-point-free involution of N_p. No
involution of the graph is used.

**β_p and ν̃_p.** p′ and y are not adjacent, so they have exactly two common neighbours
(μ = 2). One is p. The other is not a and not u (u ≁ p′), so it is a far vertex
{p′, β_p(u)}. Counting from the side of star(p′) shows β_p : N_p → N_p is a bijection with
β_{p′} = β_p⁻¹. Put ν̃_p = t ∘ β_p, so the neighbour of y in star(p′) is {p′, ν̃_p(u)′}.
Up to here nothing uses τ.

**What τ adds.** Applying τ to {p, u} ~ {p′, β_p(u)} gives {p′, u′} ~ {p, β_p(u)′}, that is
β_{p′} = t β_p t. With β_{p′} = β_p⁻¹ this says (t β_p)² = 1: ν̃_p is an involution. It is
fixed-point-free because ν̃_p(u) = u would mean y ~ τy, which is excluded (fact 3.1 of the
block analysis, `X_self_flip`). Also μ_{p′} = t μ_p t, ν̃_{p′} = t ν̃_p t, and
{p, ν̃_p(u)} ~ τ{p, u}.

**Cross identity (no τ).** ν̃_p(u) = u′ iff β_p(u) = u iff {p, u} ~ {p′, u} iff
μ_u(p) = p′.

**Partner type.** The common neighbours of y and τy = {p′, u′} form one τ-orbit
(`Z2Partner.partner`). A far vertex {p, v} is adjacent to y iff v = μ_p(u), and to τy iff
v = ν̃_p(u) (from β_{p′} = t β_p t). So the partner orbit meets the edge {p, p′} iff
μ_p(u) = ν̃_p(u), and the partner type is

  M(O_y, O_y*) = [μ_p(u) = ν̃_p(u)] + [μ_u(p) = ν̃_u(p)].

**Twin equivalences.** The partner of y has type 2 iff y ~ {p, u′} and y ~ {p′, u}, i.e.
iff μ_p(u) = u′ and μ_u(p) = p′. Quantifying over all ordered pairs and using the cross
identity:

  Twin ⟺ μ_p = t on N_p for every p ⟺ ν̃_p = t on N_p for every p.

All identities of this section are checked on both controls by scripts/z2_twin_controls.py
(EXPLORED). Both controls are twin, so "if not twin then …" statements are checked only
vacuously; the script marks them.

## 3. An involution-free reformulation

For an edge xy of a graph with λ = 1, μ = 2, let c be the third vertex of its triangle. For
z ∈ N(x) \ {y, c}, the vertices y and z are non-adjacent (otherwise z would be a second
common neighbour of x, y), so they have a second common neighbour φ(z) ∈ N(y) \ {x, c}.
Call the edge regular in the direction x → y if φ maps the λ-matching of N(x) to that of
N(y): φ(z′) = φ(z)′.

For the edge {a, p} the map φ is u ↦ {p, u}, and the matching of N(p) restricted to star(p)
is μ_p. So {a, p} is regular iff μ_p = t on N_p, and Twin says exactly that the 14 edges at
the fixed vertex are regular. The involution does not appear in this condition. The script
checks the equivalence at each edge {a, p} and finds every edge of both controls regular
(36 of 36 directed edges in Paley(9), 5346 of 5346 in BvLS).

By §5, a Conway graph with an involution fixing a has an irregular edge at a. Whether every
Conway graph, with or without an involution, has an irregular edge is not addressed here
(PENDING; the proof of §5 uses τ).

## 4. The abelian Cayley explanation, corrected

docs/hZ2_block_analysis.md §6 and §7c say the twin property is automatic in an abelian
Cayley graph because (p + u) − (p − u) = 2u = −u ∈ S. As written this uses 2u = −u, which
is not a general abelian-group fact. The conclusion is still right for the graphs in
question, because λ = 1 forces exponent 3:

Let Γ = Cay(G, S), G abelian, S = −S, 0 ∉ S, with λ = 1. For s ∈ S the map x ↦ s − x is
an automorphism that swaps 0 and s, so it fixes the unique common neighbour c of 0 and s:
s − c = c, i.e. s = 2c. Applying the same to the edge {0, c}, whose common neighbour is s,
gives c = 2s. Hence s = 4s and 3s = 0. If Γ is connected, G = ⟨S⟩ is an elementary abelian
3-group. Then u′ = −u, the far vertex of {p, u} is p + u, and the twin property holds at
every vertex. (Hand-derived; both controls are Cayley graphs on F₃² and F₃⁵.)

Consequence: no abelian Cayley graph is a Conway graph, since 99 is not a power of 3. The
Cayley heuristic says nothing about k = 14.

## 5. The all-twin obstruction (PROVED, choice-free)

`Z2NoTwin.no_twin (hC : FlipConway X) (hT : Twin X) : False`. This confirms, with a proof
checked in the kernel, the candidate in the lead's scratch/twin_obstruction_candidate.md.
The formal proof differs from the candidate in its last two steps (it uses the
neighbour-choice map `ch` instead of edge signs), but follows the same counting.

Setting: the even quotient Q of Conway/Z2Quotient.lean on the 42 τ-orbits; Q[o, o′] is the
number of neighbours of rep o in the orbit o′. Track D proved (U) Q² + Q + M = 12 I + 4 J,
(Ue) Σ_{o′ ∋ v} Q[o, o′] = 4 − 2·[v ∈ e(o)], symmetry, diagonal 0, entries ≤ 2 and exactly
one entry 2 per row. In D's numbering the orbits 2c and 2c+1 lie over the same edge-pair
c ∈ {0..20}; `mate_check` verifies in the kernel that 2c+1 is the twin orbit of 2c.

The steps, for a twin residual:
1. `Q_mate`: Q[o, mate o] = 2.
2. `sB_meet` (Ue at an edge of e(o)): the mate already uses the total 2, so Q vanishes on
   every other orbit meeting e(o).
3. `Q_prod0` (U at (o′, mate o′), where the right side is 4 − 2 = 2 and Q = 2): no orbit
   has a neighbour in both o′ and mate o′. So each edge-pair contributes at most 1.
4. `sB_one` (Ue at an edge v of c ∉ e(o); needs k = 14): the 4 edge-pairs through v that
   avoid e(o) carry the total 4, so each carries exactly 1. Hence o has exactly one
   neighbour orbit `ch X o c` over every edge-pair c disjoint from e(o).
5. `closure` (U at (o, ch o c), right side 4 − 1 = 3): the common neighbours lie over the 3
   edge-pairs disjoint from e(o) ∪ c, each contributing at most 1, so all 3 contribute:
   ch X o d = ch X (ch X o c) d for each such d.
6. `no_twin`: take x0 = {0, 2} over {E0, E1} and y0 = {0, 4} over {E0, E2}. (U) gives
   (Q²)[x0, y0] = 3, and all contributions come from the six edge-pairs inside E3..E6
   (`tT_G`). For complementary pairs ({3,4}, {5,6}), ({3,5}, {4,6}), ({3,6}, {4,5}),
   step 5 applied to x0 and y0 shows that x0 and y0 choose the same orbit over one member
   iff over the other (`G_pair`). The count is even, not 3.

Where k = 14 enters: in step 4 (4 edge-pairs through v avoid e(o), against the total 4 of
(Ue)) and step 5 (3 edge-pairs avoid two disjoint edge-pairs). In general the row of o
carries k − 4 over C(m−2, 2) disjoint edge-pairs, m = k/2, and saturation needs
2m − 4 = (m−2)(m−3)/2, i.e. m = 2 or m = 7. Positive controls (EXPLORED, script section 5):
steps 1 to 3 and the inputs (Q²) = 3 of steps 5 and 6 hold on BvLS(243) (k = 22); saturation fails
there (18 over 36 edge-pairs) and the closure of step 5 holds in only 5940 of 41580
instances. Paley(9) (m = 2) has no disjoint edge-pairs and is vacuous. So the controls
contradict none of the general steps, and the argument does not apply to them.

## 6. Answer to the question

*Must all star maps be the twin in Conway parameters?* No residual has them all twin
(`noTwin`). The statement "∀ X, FlipConway X → Twin X" is therefore equivalent to
"¬∃ X, FlipConway X" (`twin_iff_noResidual`), which is hZ2 in block form
(`noInvolutionOneFixed_iff_block`). It is not a weaker lemma.

*The precise remaining statement.* By `noInvolution_iff_case10`:

  hZ2 ⟺ (¬∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬∃ X, FlipConway X ∧ PartnerAt X cn0),

with cn1 = {0, 4}, cn0 = {4, 6} (partner types 1 and 0 at y0 = {0, 2}). Every hypothetical
residual has some orbit of partner type ≤ 1, and `twin_of_no10` (Conway/Z2Twin.lean:246)
relabels it into case 1 or case 0. Case 2 needs no separate treatment.

*Obstruction to extending §5 to cases 1 and 0.* Step 2 uses that the 2-entry of the row
lies over e(o). For a partner of type 1 (sharing edge i with e(o)), (Ue) at the other edge
j of e(o) leaves two 1-entries on orbits through j, and the disjoint edge-pairs carry 8 over
10 edge-pairs; for type 0 the meeting orbits carry 3 or 4 and the partner (entry 2) sits
over a disjoint edge-pair. In both cases step 4 has slack and the closure and parity steps do not follow.
No contradiction for cases 1 or 0 was found; they are PENDING.

## 7. Consequences for the CNF route

- `noInvolution_of_cnf10` needs only the 16 level-2 CNFs `cnfZ2b` of cases 1 and 0
  (`subcases10`, Conway/Z2Twin.lean:370). The 7 case-2 subcases (Z2_c2_*) and `cnfZ2T` are
  not needed for hZ2. This includes Z2_c2_s2, Z2_c2_s6, Z2_c2_s45 (12 h timeouts) and their
  cube and third-level refinements. The lead should decide whether to keep those runs.
- The lead's draft Conway/Z2TwinBridge.lean (16 → 12 parents plus `cnfZ2T`, 13 obligations)
  can drop the `cnfZ2T` obligation. I did not read or edit that file.
- No CNF was refuted here, no SAT was run, and no claim is made about any Z2_c1_* or
  Z2_c0_* instance.
- The planned standalone exporter Conway/Z2TwinCnf.lean for `cnfZ2T` was not written:
  `cnfZ2T` is superseded by `noTwin`. A SAT refutation of it would add nothing to hZ2.

## 8. Controls script

scripts/z2_twin_controls.py (Track C; it imports the two constructions from
scripts/z2_bvls_positive_control.py, which it does not modify). The header lists only the
checks it executes. Removed from the previous version: the unsupported "abelian-Cayley
fact" bullet (replaced by the hand proof of §4) and an unused variable. Added: β_p checks,
the per-edge equivalence "edge {a, p} regular iff μ_p = t", and the quotient checks of §5.
No stochastic local search was run or restarted.
