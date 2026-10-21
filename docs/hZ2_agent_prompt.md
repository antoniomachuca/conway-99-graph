# Mission: close or further reduce hZ2 (no involutions) for Conway's 99-graph

You lead a small team of agents in the Lean 4 repository at
`/Users/antoniomachuca/Documents/Conway's 99-Graph Problem`.
Start from branch `feat/aut-trivial-reduction` (commit 3802a98 or later). Create your own
branch (`feat/hz2-<topic>`) and give every agent its own git worktree.

Read these completely before doing anything:
- `AGENTS.md`: mandatory rules. Four-state taxonomy (PROVED / COMPILED / EXPLORED / PENDING),
  honesty protocol, Lean 4.33.1 pitfalls. §7 item 2 is the hZ2 status entry.
- The header of `Conway/GrandClassification.lean`.
- `docs/hZ2_block_analysis.md`: the hand analysis, the 42-vertex reduction, the positive
  controls and the three-case split.
- `Conway/Z2Block.lean`, `Conway/Z2Partner.lean`, `Conway/Z2Cases.lean`, `Conway/Z2CNF.lean`,
  `Conway/Z2Cases2.lean`.
- `proofs/z2_cases/audit_manifest.json`: the subcases already certified.

## The target

`Conway/GrandClassification.lean` proves `conway_aut_trivial_of_hypotheses`: every
automorphism of a Conway adjacency matrix (srg(99, 14, 1, 2)) is the identity, assuming
five named hypotheses. hZ2 is:

```lean
def NoInvolutionOneFixed : Prop := ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
  ∃ t : Fin 99 → Fin 99,
    Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
    (∀ i j, A (t i) (t j) = A i j)
```

By `InvolutionFixed.conway_involution_fixed`, hZ2 is equivalent to "Aut(G) contains no
involution". p = 2 is open in the literature (Behbahani–Lam reduce the possible prime orders
to p ∈ {2, 3}). Do not expect to close it by hand. The realistic routes are certified
computation and Lean-proved reductions.

Never report hZ2, or any sub-case of it, as proved unless one of these holds:
- It is a kernel theorem whose `#print axioms` lists only [propext, Quot.sound], labelled
  PROVED (choice-free); or one that also lists Classical.choice, labelled PROVED (classical).
- It is a Lean-exported CNF with a PROVED Lean bridge, refuted with `s UNSATISFIABLE`, and the
  DRAT proof is checked by drat-trim with `s VERIFIED`. This is PROVED at CNF scope only.

## State of knowledge (2026-10-17; check each item before relying on it)

PROVED in Lean (choice-free, axioms [propext, Quot.sound]):
- `conway_involution_fixed`: a nontrivial involution t fixes exactly one vertex a.
- `Z2Block.alpha1_eq_14`: x ~ t x iff x ~ a, so α₁ = 14. `Z2Block.t_swaps`: t swaps the two
  ends of each of the 7 matching edges of N(a).
- Block form. In the labelling of `Conway/Z84Relabel.lean` rooted at a, t is one fixed
  permutation `tau0`:
  - twin (`tw14`) on the 14 neighbours;
  - `flip84` on the 84 far pairs: {p, q} ↦ {p′, q′}.

  `t_comm`, `involution_block`, and in GrandClassification `noInvolutionOneFixed_iff_block`:
  hZ2 ⟺ no `flip84`-invariant residual X : Matrix 84 84 with `ConwayAdj (block_A X)`.
- `Z2Partner.X_self_flip` and `Z2Partner.partner`: y ≁ flip y, and the common neighbours of y
  and flip y form one flip-orbit {z, flip z}. So the 42 flip-orbits are paired.
- Three-case split (`Conway/Z2Cases.lean`):
  - `relabel`: matching-preserving relabellings, the group W(B₇), keep flip-invariant Conway
    residuals.
  - `three_cases` and `noInvolutionOneFixed_iff_three_cases`: hZ2 holds iff no residual has
    the partner orbit of the far vertex {0, 2} equal to the orbit of {0, 3} (case 2), {0, 4}
    (case 1) or {4, 6} (case 0).
  - The 84 normalizing permutations are data, checked by `decide +kernel` (`z_check`).
- CNF route (`Conway/Z2CNF.lean`):
  - `cnfZ2 n`, `cnfZ2_sound` and `cnfZ2_eval`;
  - `noInvolution_of_cnf`, and in GrandClassification
    `noInvolutionOneFixed_of_cnf : Z2CnfUnsat → NoInvolutionOneFixed`;
  - exporter `lake exe z2cnf <dir>`.
- Second-level split (`Conway/Z2Cases2.lean`):
  - `level2` is generic: a kernel-checked table normalizes the partner orbit of a second far
    vertex y1_t while keeping the orbits of y0, cn_t and y1_t.
  - The split gives 23 subcases (`subcases`):
    - case 2: y1 = {4, 6}, 7 subcases;
    - case 1: y1 = {0, 3}, 9 subcases;
    - case 0: y1 = {0, 3}, 7 subcases.
  - `cnfZ2b n y1 s` is `cnfZ2 n` plus two units; `cnfZ2b_sound`; `noInvolution_of_cnf2`.
  - Exporter `lake exe z2cnf2 <dir>` writes `Z2_c{t}_s{s}.cnf`.

Hand-derived, not in Lean (PENDING formalization); see `docs/hZ2_block_analysis.md`:
- X splits as Q ⊕ Σ: Q is the τ-even 42×42 quotient with entries {0, 1, 2}; Σ is the τ-odd
  signed quotient. The equations are (U) Q² + Q = 12I + 4J − M, (Ue), (S) Σ² + Σ = 12I − G and
  (So).
- Forced spectra:
  - X: 12, 0⁷, (−2)⁶, 3⁴⁰, (−4)³⁰;
  - Q: 12, (−2)⁶, 3²⁰, (−4)¹⁵;
  - Σ: 0⁷, 3²⁰, (−4)¹⁵.
- Twin bits and the star involutions μ_p (inside star(p)) and ν̃_p (star(p) ↔ star(p′)). The
  partner type at {p, u} is [μ_p(u) = ν̃_p(u)] + [μ_u(p) = ν̃_u(p)].
  - Case 2: they agree from both sides, with value the twin.
  - Case 1: they agree from exactly one side.
  - Case 0: they agree from neither side.

EXPLORED (numerical, `scripts/z2_bvls_positive_control.py`, `scripts/z2_partner_cases.py`):
- Paley(9) and the Berlekamp–van Lint–Seidel graph srg(243, 22, 1, 2) with x ↦ −x satisfy
  every k-independent identity above. So λ = 1, μ = 2 counting alone cannot refute hZ2.
- Both controls realize only case 2. Every star involution there is the twin map.
- The stabilizer of the distinguished orbit has order 15360 and orbit sizes 1, 20, 20.

PROVED at CNF scope: 6 of the 23 subcases.
- Z2_c2_s0, Z2_c2_s1, Z2_c1_s0, Z2_c1_s2, Z2_c0_s0, Z2_c0_s44: CaDiCaL `s UNSATISFIABLE` in about
  2 s, drat-trim `s VERIFIED`, cores of 4–53 clauses.
- The cores decode to direct λ/μ or N–Δ count violations: in each, the partner of y1 lies on the
  orbit of y0 or of cn_t.
- Recorded in `proofs/z2_cases/`.

Running (certified pipeline):
- omarchy `~/conway_kit/z2b_lean_20261017`: the other 17 subcases, started 2026-10-17 19:54.
  - 12 h triage each, 3 in parallel, CaDiCaL 1.9.5 + DRAT, then drat-trim with `-c` core.
  - The sha256 values in `sha256.txt` match the Lean export of commit ee66f8a.
- Read `status.log` there first. Do not restart or duplicate these runs.
- The three level-1 runs in `~/conway_kit/z2_lean_20261017` were stopped after 3.4 h
  (`s UNKNOWN`, EXPLORED), because each case is the union of its subcases.

Superseded or invalid:
- An earlier version of this brief listed α₁ ∈ {14, 42, 70, 98}; α₁ = 14 is proved.
- `proofs/z2_h8`, `proofs/z2_h10`: drat-trim verified for their CNFs, but the Python encoder
  has no Lean bridge, so they do not count.
- `.worktrees/z2-exploration` (uncommitted): its spectrum section is wrong (the correct one is
  14¹, 3⁵⁴, (−4)⁴⁴), it misquotes Makhnev–Minakova, its Delsarte LP section is unsound, and
  its `Conway/Z2OneFixed.lean` clashes with `HasExactlyOneFixedPoint` and has no bridge.
  Read it critically or not at all.

## Tracks (run in parallel, one agent each; the lead integrates)

**A. Certify the running subcases.**
- Watch `~/conway_kit/z2b_lean_20261017/status.log`.
- For each `s UNSATISFIABLE`, `run_one.sh` runs drat-trim. Accept a case only with
  `s VERIFIED`.
- Add each certificate to `proofs/z2_cases/`, in the same format as the six already there:
  status.log, solver and check logs, the core, and an `audit_manifest.json` entry with the cnf
  and drat sha256. The DRAT file stays on omarchy, since `*.drat` is gitignored.
- Inspect every core. If a case dies in few conflicts, read off which equations the core
  uses: that is a candidate hand lemma, as with T6S (2,0) → `Conway/Z3FpfT6Pair.lean`.
- If a subcase hits its 12 h limit, hand it to Track B.

**B. Third-level Lean normal form (only for subcases that time out).**
- The second level is done (`Conway/Z2Cases2.lean`). Inside a hard subcase, use the remaining
  stabilizer to normalize a third orbit, for example the partner of a third far vertex.
- Reuse `level2` (it is generic in the vertex, the representatives and the table), with one
  kernel check per table. Export as `cnfZ2b` plus further units, with soundness and a bridge.
- Another option is a W-style lexicographic order on suitable rows, as done for hF3 in
  `Conway/Z3Fixed3WSort.lean` (aux-free pattern clauses).
- Lean-proved cases only. Never add a "symmetry-breaking" clause without a proof.

**C. The twin question (hand, then Lean).**
- Is μ_p = ν̃_p = twin for every point p?
  - A proof eliminates cases 1 and 0, leaving case 2.
  - A structural obstruction would show the controls are misleading.
- Check every identity on both controls before formalizing (Track F).
- Anything that holds for Paley(9) and BvLS(243) cannot refute case 2. Killing case 2 needs
  k = 14-specific arithmetic (for example r − s = 7) or a search.

**D. The 42-vertex quotient in Lean.**
- Formalize facts 3.2 (incidence counts) and the reduction X ≅ Q ⊕ Σ with (U), (Ue), (S),
  (So).
- If it proves cleanly, consider a second, smaller CNF on the quotient. The soundness
  direction must go from the graph to the CNF.

**E. Literature.** Read-only; no claim without a page number. Files under `references/`:
- `thesis_behbahani_lam_2009.pdf` (the p = 2 material);
- `paper_behbahani_lam_2011.md`;
- `slides_makhnev_2009.pdf`;
- `paper_makhnev_minakova_2004.md`;
- `paper_cesarz_woldar.pdf`;
- `paper_crnkovic_maksimovic.pdf`;
- `paper_thakkar_2026.pdf`.

Produce `docs/hZ2_literature.md`. List every known constraint on involutions of
srg(99, 14, 1, 2), with its exact source and whether it is already formalized. Look
especially for any published computer search for p = 2.

**F. Skeptical verifier (always running).**
- Re-derive every new claim independently.
- Run `#print axioms` and grep for `sorry`.
- Check that each Lean statement says what the report claims.
- Run `python3 -I scripts/z2_bvls_positive_control.py` after any change to the identities.

## Lean rules (learned in this repository)

**Toolchain:**
- Lean 4.33.1, core library only, with no Mathlib.
- Use the project's `sumFin`, `PrimeOrbits.orbit_count`, the `Z3FpfOrbitMatrix.sumFin_*`
  helpers, and the `ConwayCNF` counter infrastructure (`eqEncode`, `allocSpecs`,
  `allocBlock_true`).

**Axioms:**
- Target [propext, Quot.sound]; check `#print axioms` after every theorem.
- Observed sources of Classical.choice:
  - `by_cases`, `split`, `grind`;
  - some `simp` lemmas;
  - `beq_self_eq_true` on Nat, and `Int.natCast_eq_zero` (use `Int.ofNat.inj`);
  - `omega` on goals that are conjunctions, or with ↔ hypotheses, or with a negated
    conjunction anywhere in the context (`clear` it first).
- Use `if h : P then … else …` on atomic tests, and close conjunction goals with
  `⟨by omega, by omega⟩`.

**Tactic behaviour:**
- `omega` treats `Fin.val` and `fun x => ↑x` as different atoms. It also treats `Fin.val` of
  an anonymous constructor as opaque; use `show` or a typed `have` first.
- `(⟨…⟩ : isS …)` elaborates to the unfolded type, so `rw [if_pos …]` then misses the folded
  `if`. Use `show isS … from ⟨…⟩`.
- `rw` cannot match `block_A ?X …` lemmas against `block_A (fun y z => …)`. Use a named
  function such as `Z2Block.pullX`.
- `(a, L).2 = L` by `rfl` hits max recursion when L contains `List.filter … (List.finRange 84)`
  with `B_val`. Prove such lemmas by `unfold f; dsimp only`.
- Kernel `decide` must not range over `B_val`/`K_val` arrays. Check against the structural
  generators (`nePair`, `ind`, `pairIndex`) with Bool `List.all` checks, as in
  `Z2Block.far_check` and `Z2Block.z_check`.
- `pkill -f` over ssh matches its own shell. Use a bracket pattern such as
  `pkill -f "[c]adical …"`.

**Building:**
- Build one heavy target per `lake build`; memory on the Mac is limited.
- Use `lake env lean <file>` while iterating.
- The root `Conway.lean` must keep loading (`lake env lean Conway.lean`).

**Documentation:**
- Every new theorem gets a docstring with its status and axiom set, and a `#print axioms`
  line in its file.
- Update AGENTS.md §7 and the GrandClassification header only for facts that are proved.

## SAT rules

- Never run SAT on the Mac. Use omarchy: `ssh antoniomachuca@100.124.116.26`. The tools
  (CaDiCaL, Kissat, ParaFROST GPU, drat-trim) are in `~/conway_kit/tools/`.
- Script template: `run_one.sh` in `~/conway_kit/z2b_lean_20261017/` (CaDiCaL + DRAT, then
  drat-trim with `-c` core). Queues run as
  `setsid nohup nice -n 10 sh -c "xargs -P 3 -I{} ./run_one.sh {} <seconds> < queue.txt"`.
- ParaFROST GPU: always pass `-no-sigmalive` together with `-proof`. Without it the solver
  segfaults (muhos/ParaFROST issue #21).
- drat-trim:
  - Pass `-t`; the default timeout is 20000 s.
  - Strip `\r` from its log before grepping for the verdict.
  - Keep `-c core.cnf` and inspect the core.
- omarchy is at full load (about 15 solvers on 8 physical cores). Running as of 2026-10-17
  20:10:
  - `t6s_lean_20261017`;
  - `fixed3_nf_lean_20261017`;
  - `fixed3_w_20261017`;
  - `z2b_lean_20261017`.

  Stopped and superseded: `z2_lean_20261017`, `fixed3_cases_20261017`,
  `fixed3_nf_explore_20261017`.

  Never kill a process you did not start; ask the user.
- Upload new CNFs gzipped and check sha256 on omarchy against the Lean export before
  launching. Write a `provenance.txt` with the commit and the Lean bridge.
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

1. Track A: read `~/conway_kit/z2b_lean_20261017/status.log`; certify and record every
   finished subcase.
2. Track B: for each subcase that timed out, a Lean-proved third-level split, with exported
   CNFs, sha256 and a bridge.
3. Track C: a written answer to the twin question, proved, refuted, or reduced to a precise
   lemma, checked on both controls.
4. Track D: the quotient reduction (U) and (Ue) in Lean.
5. Track E: `docs/hZ2_literature.md`.
