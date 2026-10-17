# Mission: verifiable progress on hZ2 (no involutions) for Conway's 99-graph

You lead a small team of agents in the Lean 4 repository at
`/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`.
Start from branch `feat/aut-trivial-reduction`. Create your own branch
(`feat/hz2-<topic>`) and give every agent its own git worktree.

Read these completely before doing anything:
- `AGENTS.md`: mandatory rules. Four-state taxonomy (PROVED / COMPILED / EXPLORED / PENDING),
  honesty protocol, Lean 4.33.1 pitfalls.
- The header of `Conway/GrandClassification.lean`.
- The header of `Conway/InvolutionFixed.lean`.
- `docs/hLit_source_audit.md`.

## The target

`Conway/GrandClassification.lean` proves `conway_aut_trivial_of_hypotheses`: every
automorphism of a Conway adjacency matrix (srg(99, 14, 1, 2)) is the identity, assuming
five named hypotheses. hZ2 is:

```lean
def NoInvolutionOneFixed : Prop := ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
  ∃ t : Fin 99 → Fin 99,
    Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
    (∀ i j, A (t i) (t j) = A i j)
```

`InvolutionFixed.conway_involution_fixed` (PROVED, axioms [propext, Quot.sound]) shows that
every nontrivial involution fixes exactly one vertex. So hZ2 is equivalent to "Aut(G) contains
no involution". This is the open core of the problem: Behbahani–Lam (2011) reduce the possible
prime orders to p ∈ {2, 3}, and p = 2 is open in the literature. Do not expect to close it.
The goal is verifiable reductions.

Never report hZ2, or any sub-case of it, as proved unless one of these holds:
- It is a kernel theorem whose `#print axioms` lists only [propext, Quot.sound], labelled
  PROVED (choice-free); or one that also lists Classical.choice, labelled PROVED (classical).
- It is a Lean-exported CNF with a PROVED Lean bridge, refuted with `s UNSATISFIABLE`, and the
  DRAT proof is checked by drat-trim with `s VERIFIED`. This is PROVED at CNF scope only.

## State of knowledge (check each item before relying on it)

PROVED in Lean (choice-free):
- t fixes exactly one vertex a: `conway_involution_fixed`.
- `CharInt.char_integrality`: α₁ + 4α₀ ≡ 4 (mod 7), where α₀ = number of fixed vertices and
  α₁ = #{x : A x (t x) = 1}. With α₀ = 1 this gives α₁ ≡ 0 (mod 7).
- Tools:
  - `PrimeOrbits.orbit_count`: orbit counting for any s with s^[p] = id on any Fin n.
  - `PrimeOrbits.cn`: the unique common neighbour of two adjacent vertices.
  - `PrimeOrbits.fixed_nbr_even`.
  - `Conway/SquareZeroTrace.lean`: square-zero matrix ⇒ trace ≡ 0 (mod 7); the proof is
    specific to 7.

Derived by hand in the previous session, NOT yet in Lean (first tasks; verify them):
- α₁ ≡ 2 (mod 4). t permutes the 693 edges. Only one vertex is fixed, so an edge mapped to
  itself is {x, t x} with x ~ t x, and there are α₁/2 of them. Orbit counting gives
  α₁/2 ≡ 693 ≡ 1 (mod 2).
- Hence α₁ ∈ {14, 42, 70, 98}, since α₁ ≤ 98, α₁ ≡ 0 (mod 7) and α₁ ≡ 2 (mod 4).
- The orbit matrix (1 + 49 orbits, sizes 1 and 2) then has trace α₁/2 ∈ {7, 21, 35, 49} and
  eigenvalue 3 with multiplicity 26 + α₁/14.
- t acts on N(a), a perfect matching of 7 edges, without fixed vertices. The number e₀ of
  t-invariant edges inside N(a) is odd. The t-invariant triangles are exactly the e₀
  triangles {a, x, t x}; this agrees with 231 triangles being odd.

Earlier hZ2 work in the worktree `.worktrees/z2-exploration` is uncommitted. Read
`docs/z2_exploration_report.md` there critically. An audit found:
- **Spectrum:** the correct spectrum is 14¹, 3⁵⁴, (−4)⁴⁴; the report's §2 is wrong.
- **Literature:** §2.1 misquotes Makhnev–Minakova.
- **Delsarte LP section:** unsound.
- **Taxonomy:** items labelled PROVED there are Python or hand arguments, EXPLORED at best.
- **`Conway/Z2OneFixed.lean`:**
  - It redefines `Matrix99.HasExactlyOneFixedPoint`, which clashes with
    `Conway/CauchyReduction.lean`; reuse the existing definition.
  - It only reformulates a fixed `tau99` in block form; there is no bridge from an arbitrary
    involution.
- **SAT certificates** under `proofs/z2_h8` and `proofs/z2_h10`: drat-trim verified for
  their CNFs, but the Python reduction to those CNFs is not certified.

## Tracks (run in parallel, one agent each; the lead integrates)

**A. Pencil-in-Lean invariants.** Highest priority; cheap; must be choice-free.
1. Prove α₁ ≡ 2 (mod 4) by orbit counting on edges. Encode edges as a `Fin n`, the way
   `Conway/Z3Fixed3Mod3.lean` encodes vertex triples as `Fin 970299` to apply
   `orbit_count`. Then prove α₁ ∈ {14, 42, 70, 98} and e₀ odd.
2. Search systematically for more parity and mod-7 invariants. Take small substructures
   whose total count is fixed by the parameters (99, 14, 1, 2), count the t-invariant ones,
   and express that count through α₁, e₀ and local counts. Candidates:
   - 4-cycles: 2079 in total; every non-edge is a diagonal of exactly one.
   - Paths of length 2 and 3.
   - Flags.
   - The 84 non-neighbours of a (42 orbits).
   - Pairs at distance 2 with their μ-structure.

   Each congruence is a small Lean theorem. Look for a contradiction, or for a reduction to
   a few cases.
3. Local structure at a. The 14 neighbours of a fall into 7 t-orbits, which pair up into
   matching edges. The second subconstituent (84 vertices) has an equitable partition by
   distance to a and t-structure. Follow the fixed-3 work: `Conway/Z3Fixed3Trace.lean`,
   `Conway/Z3Fixed3Normal.lean`.

**B. Orbit-matrix route (Lean side first).**
- Define the 50×50 orbit matrix of an involution, with orbit sizes (1, 2⁴⁹). Patterns:
  `Conway/Z3Fixed3OrbitMatrix.lean`, `Conway/Z3Fixed3NonExistence.lean`,
  `ConwayOrbit.z3Fixed3OrbitIndexing`.
- Prove the bridge from the graph, trace = α₁/2, the four α₁ cases, and the row facts.
- Only then consider a Lean-exported CNF (patterns: `Conway/Z3Fixed3CNF.lean`,
  `Conway/Z3Fixed3CNFNF.lean`). A 50×50 matrix with size-2 orbits is far larger than the
  cases solved so far, so a Lean-proved normal form (symmetry breaking) is mandatory.

**C. Literature and feasibility.** Read-only; no claim without a page number. Files under
`references/`:
- `thesis_behbahani_lam_2009.pdf` (the p = 2 material)
- `paper_behbahani_lam_2011.md`
- `slides_makhnev_2009.pdf`
- `paper_makhnev_minakova_2004.md`
- `paper_cesarz_woldar.pdf`
- `paper_crnkovic_maksimovic.pdf`
- `paper_thakkar_2026.pdf`

Also read `manuscript/conway_involutions.tex` and `docs/technical_report.md`.

Produce `docs/hZ2_literature.md`: every known constraint on involutions of srg(99, 14, 1, 2),
each with its exact source, and whether it is already formalized.

**D. Skeptical verifier (always running).**
- Re-derive every new claim independently.
- Run `#print axioms` and grep for `sorry`.
- Check that each Lean statement says what the report claims.
- Use positive controls. Paley(9) = srg(9, 4, 1, 2) also has λ = 1, μ = 2 and has
  involutions. Any identity that uses only λ = 1, μ = 2 must hold there; check it by
  computation before formalizing.

## Lean rules (learned in this repository)

**Toolchain:**
- Lean 4.33.1, core library only, with no Mathlib.
- Use the project's `sumFin`, `PrimeOrbits.orbit_count` and the `Z3FpfOrbitMatrix.sumFin_*`
  helpers.

**Axioms:**
- Target [propext, Quot.sound]; check `#print axioms` after every theorem.
- Observed sources of Classical.choice:
  - `by_cases`, `split`, `grind`;
  - some `simp` lemmas;
  - `omega` on goals that are conjunctions, or with ↔ or negated-conjunction hypotheses;
  - `beq_self_eq_true` on Nat.
- Use `if h : P then … else …` on atomic tests, and close conjunction goals with
  `⟨by omega, by omega⟩`.

**Tactic behaviour:**
- The `rfl` that `rw` tries at the end uses reducible transparency only.
- `omega` treats `Fin.val` of an anonymous constructor as an opaque atom; use `show` first.
- Do not use `rfl` or `decide` on large sums; kernel `decide` on large searches is
  infeasible.

**Building:**
- Build one heavy target per `lake build`; memory on the Mac is limited.
- Use `lake env lean <file>` while iterating.

**Documentation:**
- Every new theorem gets a docstring with its status and axiom set, and a `#print axioms`
  line in its file.
- Update AGENTS.md §7 and the GrandClassification header only for facts that are proved.

## SAT rules (only if a track reaches a Lean-exported CNF)

- Never run SAT on the Mac. Use omarchy: `ssh antoniomachuca@100.124.116.26`. The tools
  (CaDiCaL, Kissat, ParaFROST GPU, drat-trim) are in `~/conway_kit/tools/`.
- Script templates in `~/conway_kit/fixed3_nf_lean_20261017/`: `run_one.sh` (CaDiCaL),
  `run_kissat.sh`, `run_parafrost.sh`.
- ParaFROST GPU: always pass `-no-sigmalive` together with `-proof`. Without it the solver
  segfaults (muhos/ParaFROST issue #21).
- drat-trim:
  - Pass `-t`; the default timeout is 20000 s.
  - Strip `\r` from its log before grepping for the verdict.
  - Keep `-c core.cnf` and inspect the core when a hard instance dies in few conflicts.
- Do not disturb the runs started 2026-10-17 12:19:
  - `~/conway_kit/fixed3_nf_lean_20261017`: CaDiCaL, Kissat and ParaFROST on
    `fixed3_nf.cnf`, 48 h.
  - `~/conway_kit/fixed3_nf_explore_20261017`.

  Never kill a process you did not start; ask the user.
- Suspend is disabled on omarchy. Its disk is LUKS-encrypted, so never reboot it unless the
  user is at the machine. If SSH authenticates but then hangs, systemd-logind is stuck: stop
  and tell the user.

## Coordination

- **Lead:**
  - plans the tracks;
  - gives each agent its own worktree and branch;
  - merges only verified work;
  - keeps `docs/hZ2_progress.md`, a dated log of claim, status, evidence and commit.
- **Agents:**
  - commit small, verified steps;
  - end commit messages with the attribution line your harness provides.
- **Every report:**
  - uses the four-state taxonomy and cites file:line and commit;
  - if a file on disk contradicts a claim, says exactly: "The claim is false according to
    the current state of the repository."
- **Report to the user at each milestone:** what is new and PROVED, what is EXPLORED, what
  was ruled out, and what to try next.

## First milestones (in order)

1. Track A1: `Conway/Z2Invariants.lean` with `alpha1_mod4`, `alpha1_cases`
   (α₁ ∈ {14, 42, 70, 98}) and `e0_odd`, all choice-free.
2. Track C: `docs/hZ2_literature.md`.
3. Track A2: at least three new invariant congruences, each checked first on Paley(9); or a
   clear note on why a candidate fails.
4. Track B: the 50×50 orbit-matrix bridge and the trace lemma.
