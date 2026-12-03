/-
  ConwayLattice/R13.lean

  Top-level umbrella module for the complete formalized M1–M9 chain:
  * `ConwayLattice.QuadraticGaussSumSign` (M6): exact sign of the rank-1 complex quadratic Gauss sum.
  * `ConwayLattice.EvenOrthSublattice` (M5): orthogonal even sublattices of positive-definite lattices.
  * `ConwayLattice.DiscriminantGroupMilgram` (M3–M4): discriminant group, overlattice Gauss-sum
    invariance, and Milgram's formula for even positive-definite integer lattices.
  * `ConwayLattice.VanDerBlij` (M7): even unimodular rank mod 8 and van der Blij's theorem.
  * `ConwayLattice.R13Oddity` (M1): mod-7 Gauss sums, phase equation, and characteristic-vector lemma.
  * `ConwayLattice.R13QuadSumF7` (M2): Gauss sums of arbitrary nondegenerate quadratic forms over `F₇^k`.
  * `ConwayLattice.R13Bridge` (M8): unconditional `R13` (`rank_{F₇}(M_sS)` odd, `≤ 13`) and `ε₁ = +1`
    directly on `Matrix99.Z2Quotient.QuotientSystem Q S`.
  * `ConwayLattice.R13Downstream` (M9): `R13+Leg`, `Leg49`, `Rank2_49`, unconditional diagonal/pair/linear
    `Val7_Odd` at `r = 13`, and rank-12 `O(49)` invariance (`Leg49`/`Rank2_49` at `r = 12`).

  Note: `r00` ($K = \emptyset$) and `hZ2` (`NoInvolutionOneFixed`) remain PENDING.
-/

import ConwayLattice.QuadraticGaussSumSign
import ConwayLattice.EvenOrthSublattice
import ConwayLattice.DiscriminantGroupMilgram
import ConwayLattice.VanDerBlij
import ConwayLattice.R13Oddity
import ConwayLattice.R13QuadSumF7
import ConwayLattice.R13Bridge
import ConwayLattice.R13Downstream
