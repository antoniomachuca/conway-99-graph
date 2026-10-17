# t = 6: hand notes on the σ cases (2026-10-17)

Hand-derived; not formalized unless a Lean name is given. States follow AGENTS.md §2.

## Case (n, b) = (2, 0): PROVED

`T6P.no_case_2_0` (Conway/Z3FpfT6Pair.lean), choice-free. It also has a CNF certificate
(proofs/z3_fpf_t6s/).

## Case (n, b) = (3, 1): forced structure, no contradiction

The matching σ pairs 1↔6, 2↔3, 7↔11, 8↔12, 9↔13 and 10↔14. The T-T pair {2, 3} meets the
bound of `T6P.tt_pair_n_ge3` with equality: 2(12 − 3) = 18 = 15 + 3. Write B_k j for the number
of shifts s with S k j s, and "outside" for the 20 orbits not in P ∪ {0}: 4, 5 and 15..32.

**Forced by the equality, with the degree count 14 = 2 + 1 + 1 + (outside edges):**
- imass 2 = imass 3 = 9.
- Each of 2, 3 has exactly one edge to the triangle orbits {4, 5}.
- Each outside orbit has exactly one edge to {2, 3}: B 2 j + B 3 j = 1.
- Every orbit k ∈ P \ {2, 3} has exactly 10 edges to the outside orbits. It meets the
  vertices of the 10 orbits adjacent to 2 in 1 + 2 + 2 = 5 edges, and likewise for 3, by
  μ = 2 against (2, s) and (3, s).
- Orbit 1 has no further edges: 2 (own) + 1 (orbit 0) + 1 (σ partner 6) + 10 = 14.
- Each N orbit has exactly two shift ≠ 0 edges inside P. These are the shift-1 and shift-2
  permutations of lemB1 and lemB2.

**Counting cuts:**
- emass ≥ 54 gives B 1 4 + B 1 5 + B 4 5 ≤ 3.
- The exact A₀ identity gives (B 1 4 + B 1 5) + Σ_{k ∈ N}(B k 4 + B k 5) = 10. This is
  exactly lemC summed over j = 4, 5, so it is not new.

**Conclusion:** the counts are consistent. A refutation of (3, 1), if any, needs the
quadratic group-ring equations (the SAT run T6S_n3_b1), not these linear counts.
