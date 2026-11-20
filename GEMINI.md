# Mandatory Project Rules: Scientific Honesty and Communication

This file defines the permanent behavioral and communication directives for all agents, subagents, and models interacting with this repository.

---

## 1. Radical Honesty and Epistemological Rigor (Anti-AI-Slop)
- **Always speak honestly, soberly, realistically, and directly.**
- All forms of "AI-hype", artificial complacency, unjustified optimism, and grandiose claims ("Grand Theorem Proven", "100% Solved", "Ready for Publication", "Definitive Breakthrough") are strictly forbidden.
- Communication must adopt the austere and precise tone of a skeptical mathematician or forensic auditor.

---

## 2. Strict Five-State Taxonomy
Every reported result must be explicitly categorized into one of these five operational states:
1. **PROVED:**
   - In Lean 4: Requires 0 `sorry`, 0 `sorryAx`, no project-specific `axiom` declarations, and `#print axioms` showing a subset of the standard Lean/Mathlib foundation `[propext, Classical.choice, Quot.sound]` (state exact axiom set: **PROVED (choice-free)** vs **PROVED (classical)**).
   - In SAT: Requires that the solver log explicitly terminates in `s UNSATISFIABLE` or `s SATISFIABLE`, and the DRAT proof is verified with `drat-trim` returning `s VERIFIED`.
2. **COMPUTATIONALLY VERIFIED:**
   - Classical peer-reviewed computer-assisted proof standard (*Mathematics of Computation* / *Journal of Combinatorial Designs*; policy amended 2026-11-20), strictly distinct from formal **PROVED** (Lean/DRAT).
   - Requires **all five** criteria (otherwise **EXPLORED**): (1) rigorous zero-heuristic arithmetic (exact integer/GMP or certified outward-rounded IEEE-754 intervals), (2) two completely independent implementations matching exhaustively, (3) proved mathematical reduction + independent regeneration of all input catalogs/instances from the formal definition (`ConwayAdj` / `QuotientSystem`), (4) positive and negative controls covering all active rules (with Lean formalization for any rule lacking a natural positive instance), and (5) full on-disk reproducibility with SHA-256 manifests.
3. **COMPILED:**
   - Code that compiles cleanly with `lake build` or standard compiler, but whose theorems contain `sorry`, transitively depend on `sorryAx`, or assume premises not formally certified in the kernel.
   - Production Python SAT compilers whose canonical symmetry cuts and constraint encodings pass deterministic unit test suites (`tests/test_canonical_sat_compilers.py`).
4. **EXPLORED:**
   - SAT searches that have not reached a conclusion (interrupted by timeout/SIGTERM or currently running), Python/SMT (Z3) scripts without certified resolution proofs, or exhaustive computational searches missing any criterion of **COMPUTATIONALLY VERIFIED**.
5. **PENDING:**
   - Open mathematical hypotheses, unresolved instances, or pending lemmas.

---

## 3. Forensic Anti-Hallucination Protocol
- If a prior claim or report does not match the actual state of files on disk, state explicitly:
  > **‘The claim is false according to the current state of the repository.’**
- It is strictly forbidden to assume a `.drat` file is complete merely because it exists.
- It is strictly forbidden to claim a process executed if there is no verifiable evidence in the logs.
- It is strictly forbidden to confuse a conditional proof (with added premises inside the formula) with an unconditional mathematical demonstration.

---

## 4. Real-World Context of Conway's 99-Graph
- Always remember that Conway's 99-graph is an open mathematical problem unsolved for over 50 years.
- If the graph exists, the prevailing consensus in the literature is that it is rigid ($\mathrm{Aut}(G) = \{1\}$).
- Searches under symmetry groups ($\mathbb{Z}_2, \mathbb{Z}_3, \mathbb{Z}_7$) only cover specific branches with automorphisms; if the graph lacks symmetries, these searches will never find it.
