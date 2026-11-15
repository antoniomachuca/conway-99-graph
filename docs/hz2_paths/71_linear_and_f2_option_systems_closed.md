# Note 71: linear and F₂ option systems for IL, state on 2026-11-15

This note continues note 70. **IL** is the claim that every line through a has K-degree ≥ 1.

On 2026-11-14 and 2026-11-15, four systems of exact linear algebra over F_p were built and swept: T1, C6, the F₂ quadratic, and C5. Each passes Gate 0 in its own encoding, but no new ingredient in it refutes any class of an isolated line. All four results are **EXPLORED**. **IL stays PENDING, and so does hZ2. No K-type of r00–r07 was removed.**

None of these systems used a SAT, SMT or MILP solver. Each was a finite-field consistency test with certificates checked against the full matrix (`verify_cert`).

## 1. Results

Patterns are those of an isolated line e: (2,2,2) has 20 classes, (4,2) has 240 and (6) has 2806.

| System | Directory (scratch/) | Gate 0 | Targets |
|---|---|---|---|
| **T1**: one-line option system (orbit, C1, B, N rows + k = 14 block law) | hz2_global_20261114 (REPORT.md) | Passes. It refutes kdeg6 mod 2, which no CNF method did (note 70 §1), and refutes (3,3) 66/66. | Consistent mod 2, 3, 5, 7 and P on (2,2,2) 20/20, (4,2) 240/240 and a (6) sample of 60/60. It kills only the τ = 3 block-union parity patterns. |
| **C6**: W–W lift of one line | hz2_global_20261114 (REPORT_C6.md) | Passes. | The projection rank gives extra = 0, so C6 = T1. Pair-level lifting adds nothing. |
| **F₂ quadratic** H² + H = Mq (mod 2), with H = Q mod 2 | hz2_f2_20261115 (REPORT.md, audited) | **Fails as a new ingredient.** Alone it refutes neither kdeg6 nor (3,3): its rows add rank 0 to T1 (167 → 167, 247 → 247). It rejects the linear points X2–X4 globally (868 / 784 / 924 failed entries) and fails L2 at 7/7 of their lines. | Mod-2 witnesses with all nine checks: (2,2,2) 20/20, (4,2) 240/240, (6) 2806/2806 (17 of them only under a rank-window filter). T1 mod 4 consistent: 20/20, 240/240, 60/60. |
| **C5**: two-line system (T1 at anchors p, q on lines e ≠ f + coupling rows) | hz2_twoline_20261115 (REPORT.md, audited) | Passes. 20142 control anchor pairs with 0 row failures; block law on Paley(9); kdeg6 and (3,3) 66/66 INCONSISTENT(certified) mod 2. | 37080 (e, f) pairs. Every e class keeps at least 102 f pairs consistent mod all five primes. No e class has all of its f pairs inconsistent mod 2 or mod 3. |

C5 was sampled. All 20 classes of e = (2,2,2) were run, 24 of (4,2) (stride 10) and 24 of (6) (stride 117). The f catalog took stride 20 for (6) and stride 6 for the other allowed patterns. C5³ (three lines) was not run.

## 2. Facts established (hand derivations checked numerically, EXPLORED, not in Lean)

- **Commutation.** From (U), with the partner entry 2 ≡ 0, H² + H ≡ Mq (mod 2). From (Ue), HEᵀ ≡ 0, hence HM = MH = 0 and H·Mq = Mq·H. So the commutation adds nothing beyond (Ue).
- **Projection form.** P = H + M is a symmetric idempotent mod 2 with zero diagonal, PEᵀ = 0 and P1 = 0. rank_F₂ P = 20 at m = 7, from T = 15Q + 60I − 3Mq − 4J, T² = 105T, tr T = 2100.
- **Mod 4.** (Mq − Q)² = 13Mq − 4J + 12I − Q over ℤ. For one-hot data, the resulting column-weight condition (≡ 2 mod 4) already follows from the (U) diagonal counts and (Ue), both of which are in T1.
- **One-line conclusion.** At one line, on one-hot option vectors, the quadratic conditions L1, L2 and the mod-4 diagonal are ℤ-linear consequences of the T1 rows. The only nonlinear residue is the extension condition L3 and the rank window. L3 kills nothing, and the window constrains 17 (6) classes, all of which survive with a filter.
- **Two-line conclusion.** The C5 coupling rows [z ∈ Φ_p({q, y})] = [y ∈ Φ_q({p, z})] are consistent with T1 at both anchors on every sampled pair. Some single pairs (e, f) are inconsistent mod an odd prime, but none excludes a pattern of e.

## 3. Module committed with this note

`Conway/Z2FunnelBound.lean`, copied from `scratch/hz2_global_20261114/lean/FunnelBound.lean`. It contains `funnel_bound` and `collision_bound`: the collision bound 2τ + s⁺ + |s⁻| ≤ 4, which is P1 of the external model, holds in every `QuotientSystem Q S`. So `collision_obstruction` excludes no quotient system.

All six theorems are **PROVED (choice-free)**. It was compiled on 2026-11-15 with `lake env lean Conway/Z2FunnelBound.lean` under `scratch/lead_bounded_long_20261011.py`, which returned 0 in 4 s. The axiom output, verbatim:

```
'Matrix99.Z2Quotient.FunnelBound.E_01' depends on axioms: [propext]
'Matrix99.Z2Quotient.FunnelBound.g_zero_of_E' depends on axioms: [propext]
'Matrix99.Z2Quotient.FunnelBound.g_pm_of_E1' depends on axioms: [propext]
'Matrix99.Z2Quotient.FunnelBound.term_le' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Quotient.FunnelBound.funnel_bound' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Quotient.FunnelBound.collision_bound' depends on axioms: [propext, Quot.sound]
```

## 4. What is not to be repeated

- Further linear or F₂ systems at one line. T1 is saturated there: C6, the quadratic, mod 4 and the rank window add nothing on one-hot data.
- The two-line coupling of C5 in its current form, including the unsampled classes. A survivor in every sampled e class makes a pattern-level kill there unlikely, although the unsampled classes were not run.
- Mod-2 relaxations as evidence for anything. Their option vectors are not one-hot (|x| ≈ 190–280 against 30 orbits).

## 5. Open directions

What is missing is 0/1 integrality together with coupling among three or more lines, or an argument that is genuinely global and uses k = 14.

The remaining candidates from earlier notes are:
- the F-law of note 64;
- the parity of n₁(a) needed for GPL (note 70 §2);
- C5³, if a three-line encoding first passes Gate 0.
