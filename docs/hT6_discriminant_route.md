# hT6 by the discriminant obstruction (research note, 2026-10-21)

Status (updated 2026-10-21, branch `feat/z3fpf-discriminant`): the argument below is formalized
in `ConwayLattice/` (Lean 4.33.1 + Mathlib v4.33.1). `Matrix99.conway_no_z3_fpf` (no Conway
adjacency matrix has a fixed-point-free automorphism of order 3) is **PROVED (classical)**,
axioms `[propext, Classical.choice, Quot.sound]`. hT6 and hT27 are no longer needed; see
"Formalization" below. The sections after it are the research notes that led to the formalization.

## Formalization

| Module | Content | Axioms |
| --- | --- | --- |
| `ConwayLattice/Eisenstein.lean` | ℤ[ω] as a Euclidean domain (so a PID), conjugation, `rho : ℤ[ω] →+* ZMod 3` (ω ↦ 1), `toC : ℤ[ω] →+* ℂ` | — |
| `ConwayLattice/SatKernel.lean` | `exists_kernel_basis`: over a PID, `ker A` has a basis `B` with an integral left inverse `C` | [propext, Classical.choice, Quot.sound] |
| `ConwayLattice/Gram.lean` | `gram_lemma` (N = B K Bᴴ, K (BᴴB) = c·1), `gram_det_nonneg` | same |
| `ConwayLattice/Discriminant.lean` | `QMData` (Q, M and their equations), steps 1–5, `no_QMData : QMData → False` | same |
| `ConwayLattice/Bridge.lean` | `toQM : Z3FpfGroupRing → QMData`, `no_groupRing`, `Matrix99.conway_no_z3_fpf` | same |
| `ConwayLattice/GrandClassificationDisc.lean` | `noZ3FpfT6_holds : NoZ3FpfT6`, `conway_aut_trivial_of_hypotheses_disc` (hZ2, hP11, hF3 only) | see its `#print axioms` lines |
| `ConwayLattice/Fixed3Disc.lean` | weighted obstruction for three fixed points, `Fx3.no_Fx3Data` | [propext, Classical.choice, Quot.sound] |
| `ConwayLattice/Fixed3Bridge.lean` | orbit bijection, equations, triangle; `Matrix99.conway_no_z3_fixed3` | same |
| `ConwayLattice/GrandClassificationDisc.lean` (2) | `conway_aut_trivial_of_hZ2_hP11` (hZ2, hP11 only) | same |

Prerequisite in the main library: `Conway/Matrix.lean` declared `Function.Bijective` and a root
`f^[n]` notation, which clash with Mathlib. They were renamed to `Function.CBijective` and given
the notation name `conwayIterNotation` (37 files, mechanical). Every `Conway` module was rebuilt.

Verification:

```bash
cd ConwayLattice
lake build ConwayLattice.Bridge
lake env lean ConwayLattice/Discriminant.lean   # #print axioms lines at the end
lake env lean ConwayLattice/Bridge.lean
lake build ConwayLattice.GrandClassificationDisc
```

## Why look away from SAT

- Literature: no published result excludes a fixed-point-free order-3 automorphism of
  srg(99,14,1,2) by search. Behbahani–Lam stopped at orders 2 and 3. Cesarz–Woldar
  (arXiv:2308.02978, Algebraic Combinatorics 2025) leave order 3. arXiv:2608.11211 reports CP-SAT
  `unknown` after 1800 s on the fixed-point-free Z3 model.
- In this repository, CDCL on cnfT6/T6L/T6S/T6C/T6N ran up to 48 h per case without a verdict
  (docs/hT6_plan.md). The hard core n = 0 already resisted the October 11–13 profile sieve
  (252 open profiles, scratch/avenue2_20261011/idea_nt0.md).

## The argument (Djematene, Zenodo 10.5281/zenodo.23305123, 2026-10-11, not refereed)

The repository reviewed it twice on 2026-10-13: research/discriminant_obstruction/djematene_review/REVIEW.md
and research/discriminant_obstruction/review/REFEREE_REPORT.md. Neither found an error. I rechecked
every step by hand on 2026-10-21 and found none either. It uses no search and no value of t, so it
excludes t = 6 and t = 27 together.

Input, read off any `Z3FpfGroupRing` G (Conway/Z3FpfGroupRing.lean):

- Q_ij = Σ_s [S i j s] ∈ ℤ (the orbit matrix B): symmetric, Q·1 = 14·1, Q² + Q = 12I + 6J.
- M_ij = Σ_s [S i j s] ω^s ∈ ℤ[ω]: Hermitian (from `sym`), M² + M = 12I (the ω-character of `eq`,
  since 1 + ω + ω² = 0).
- Q ≡ M entrywise mod π = 1 − ω.

Steps (ρ : ℤ[ω] → F₃, ω ↦ 1; ρ commutes with conjugation):

1. L = ker_ℤ(Q − 3I), L' = ker_ℤ[ω](M − 3I). Both are saturated, so they are direct summands
   (ℤ and ℤ[ω] are PIDs). Pick bases B, B' with integral left inverses C, C' (CB = I, C'B' = I).
2. N = 11(Q + 4I) − 6J maps into L and is 77 on L (x ∈ L ⇒ 1ᵀx = 0). N' = M + 4I maps into L'
   and is 7 on L'. With K = CNCᵀ and K' = C'N'C'*: N = BKBᵀ, GK = 77I, G'K' = 7I, where
   G = BᵀB, G' = B'*B', d = det G > 0, d' = det G' > 0. So d = 7^α·11^β, and d' ∈ ℤ is a power of 7,
   hence d' ≡ 1 (mod 3).
3. W = ker((Q − 3I)(Q − 14I)), N_W = 3(Q + 4I) − J is 21 on W, so 11 ∤ det G_W. With [B | 1] = B_W T
   and Bᵀ1 = 0: 33d = det(T)²·det G_W. So v₁₁(d) is odd and d ≡ −1 (mod 3).
   (T is square: 33·B_W = [B | 1]·Y gives TY = 33I and YT = 33I; compare traces.)
4. ρ(N) = 2ρ(N'). So ρ(K) = 2(C̄B̄')ρ(K')(C̄B̄')ᵀ and symmetrically. det K = 77^a/d and
   det K' = 7^{a'}/d' are prime to 3, so both reductions are invertible, a = a', and
   ρ(d') = ρ(d)·det(C̄B̄')² = ρ(d).
5. 1 ≡ d' ≡ d ≡ −1 (mod 3): contradiction. So no `Z3FpfGroupRing` exists.

`fpfGroupRing` (Conway/Z3FpfGroupRing.lean:380) builds a `Z3FpfGroupRing` from any
`IsZ3FpfAutomorphism`. A Lean proof of `∀ G : Z3FpfGroupRing, False` therefore discharges the
whole fixed-point-free branch of `conway_no_z3_fpf_of_hypotheses`, replacing both hT6 and hT27.

## Feasibility probes (2026-10-21, Mac, no solver)

- Mathlib v4.33.1 is built under ConwayLattice/.lake (6.5 GB). The 2026-10-16 subproject holds only
  `ClashCheck.lean`.
- Importing `Conway.*` next to Mathlib fails at once: `Conway/Matrix.lean` defines
  `Function.Bijective` and a root-level `f^[n]` notation. I dumped the 22448 declarations of the
  `Conway.GrandClassification` environment and checked them against Mathlib's
  FreeModule.PID, Module.Projective, Matrix.PosDef, Matrix.Rank, ZMod, Complex and GaussianInt
  modules. Only those **2** names clash.
- This Mathlib has no Eisenstein-integer PID (no `Cyclotomic/PID.lean`). ℤ[ω] must be built as a
  Euclidean domain; `Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean` is the template.
- Available: `Submodule.basisOfPid`, `Module.free_of_finite_type_torsion_free'`,
  `Module.projective_lifting_property`, `Matrix.posSemidef_conjTranspose_mul_self`,
  `Matrix.PosSemidef.det_nonneg`, `Matrix.det_mul`, `Matrix.trace_mul_comm`.

## Work plan

| Id | Task | Notes |
| --- | --- | --- |
| L0 | Remove the 2 clashes in `Conway/Matrix.lean` (rename `Function.Bijective`, give the notation a `(name := …)`) | Touches 37 files by `sed`; every module rebuilds, Z7 modules included, one heavy target per `lake build`. Alternative without the rebuild: GrandClassification takes `hFpf : ∀ G : Z3FpfGroupRing, False` and the Mathlib side proves it from a clash-free module. Then the closure is two kernel-checked pieces, not one `#print axioms`. |
| L1 | `ConwayLattice/Eisenstein.lean`: ℤ[ω], `CommRing`, star, `EuclideanDomain`, ρ to `ZMod 3`, embedding into ℂ, "d ∈ ℤ, d ∣ 7^a in ℤ[ω] ⇒ d ∣ 7^a in ℤ" | about 400 lines |
| L2 | Saturated kernel over a PID: B, C with CB = 1, AB = 0, Av = 0 ⇒ B(Cv) = v | about 200 lines |
| L3 | Gram lemma: N = BKBᴴ, (BᴴB)K = c·1, det(BᴴB) > 0 | about 200 lines |
| L4 | Steps 1–5 as `no_QM` | about 400 lines |
| L5 | Bridge from `Z3FpfGroupRing` to (Q, M), then to `IsZ3FpfAutomorphism`; GrandClassification without hT6 and hT27 | about 200 lines |

Axioms: Mathlib uses `Classical.choice`, so the result would be **PROVED (classical)**. That has
been allowed since the 2026-10-16 amendment of AGENTS.md §2.

Risks: the argument is a non-refereed preprint checked by agents only. L0 forces a full rebuild.
If L1–L4 expose a gap in the argument, the SAT route is all that remains.
