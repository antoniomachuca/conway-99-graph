/-
  ConwayLattice/ConwayLattice/R00GrandHook.lean

  Formal implication connecting `NoKEdge` (`K ≠ ∅` exclusion) and `NoR00` / `NoR00Line0Min`
  (`K = ∅` quotient-system exclusion) to `NoInvolutionOneFixed` (`hZ2`) and to triviality
  of the automorphism group of every Conway 99-graph (`Matrix99.conway_aut_trivial_of_hZ2`,
  which already discharges orders 3, 5, 7, 11 in Lean without external hypotheses).

  IMPORTANT EPISTEMOLOGICAL STATUS (AGENTS.md §2):
  * `Z2KNonEmptyHook.NoKEdge` is **COMPUTATIONALLY VERIFIED** (Note 77), NOT formally PROVED.
  * `Z2R00Hook.NoR00` and `Z2R00Hook.NoR00Line0Min` are **PENDING** (Phase 7 D1 search in
    progress).
  * Every theorem in this file is an **implication only**. Nothing here proves `NoKEdge`,
    `NoR00`, `hZ2`, `Aut(G) = {1}`, or the existence/nonexistence of Conway's 99-graph.

  Status:
  * `noInvolutionOneFixed_of_noKEdge_noR00`,
    `noInvolutionOneFixed_of_noKEdge_noR00Line0Min`,
    `noInvolutionOneFixed_of_cases9_noR00Line0Min`:
    PROVED (choice-free) as implications, axioms `[propext, Quot.sound]`.
  * `conway_aut_trivial_of_noKEdge_noR00`,
    `conway_aut_trivial_of_noKEdge_noR00Line0Min`,
    `conway_aut_trivial_of_cases9_noR00Line0Min`:
    PROVED (classical) as implications (via `conway_aut_trivial_of_hZ2`), axioms
    `[propext, Classical.choice, Quot.sound]`.
-/
import Conway.Z2R00Hook
import ConwayLattice.GrandClassificationOrder11

namespace Matrix99

/-- `NoInvolutionOneFixed` (`hZ2`) from `NoKEdge` (COMPUTATIONALLY VERIFIED) and `NoR00`
    (PENDING). Implication only; does not prove `hZ2`. PROVED (choice-free). -/
theorem noInvolutionOneFixed_of_noKEdge_noR00
    (hK : Z2KNonEmptyHook.NoKEdge) (hR00 : Z2R00Hook.NoR00) :
    NoInvolutionOneFixed :=
  Z2R00Hook.noInvolution_of_noKEdge_noR00 hK hR00

/-- `NoInvolutionOneFixed` (`hZ2`) from `NoKEdge` (COMPUTATIONALLY VERIFIED) and
    `NoR00Line0Min` (PENDING). Implication only; does not prove `hZ2`.
    PROVED (choice-free). -/
theorem noInvolutionOneFixed_of_noKEdge_noR00Line0Min
    (hK : Z2KNonEmptyHook.NoKEdge) (hR00 : Z2R00Hook.NoR00Line0Min) :
    NoInvolutionOneFixed :=
  Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min hK hR00

/-- `NoInvolutionOneFixed` (`hZ2`) from the 9-case `K ≠ ∅` exclusion and `NoR00Line0Min`.
    Implication only; does not prove `hZ2`. PROVED (choice-free). -/
theorem noInvolutionOneFixed_of_cases9_noR00Line0Min
    (h9 : ∀ c9 : Fin 9, ¬ ∃ X : Matrix 84 84, Z2KNonEmptyHook.Case9Residual c9 X)
    (hR00 : Z2R00Hook.NoR00Line0Min) :
    NoInvolutionOneFixed :=
  Z2R00Hook.noInvolution_of_cases9_noR00Line0Min h9 hR00

/-- Every automorphism of a Conway adjacency matrix is the identity, conditional on `NoKEdge`
    (COMPUTATIONALLY VERIFIED) and `NoR00` (PENDING). Implication only; does not prove
    `Aut(G) = {1}`. PROVED (classical). -/
theorem conway_aut_trivial_of_noKEdge_noR00
    (hK : Z2KNonEmptyHook.NoKEdge) (hR00 : Z2R00Hook.NoR00)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id :=
  conway_aut_trivial_of_hZ2 (noInvolutionOneFixed_of_noKEdge_noR00 hK hR00) A hA g hbij hiso

/-- Every automorphism of a Conway adjacency matrix is the identity, conditional on `NoKEdge`
    (COMPUTATIONALLY VERIFIED) and `NoR00Line0Min` (PENDING). Implication only; does not prove
    `Aut(G) = {1}`. PROVED (classical). -/
theorem conway_aut_trivial_of_noKEdge_noR00Line0Min
    (hK : Z2KNonEmptyHook.NoKEdge) (hR00 : Z2R00Hook.NoR00Line0Min)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id :=
  conway_aut_trivial_of_hZ2
    (noInvolutionOneFixed_of_noKEdge_noR00Line0Min hK hR00) A hA g hbij hiso

/-- Every automorphism of a Conway adjacency matrix is the identity, conditional on the
    9-case `K ≠ ∅` exclusion and `NoR00Line0Min`. Implication only; does not prove
    `Aut(G) = {1}`. PROVED (classical). -/
theorem conway_aut_trivial_of_cases9_noR00Line0Min
    (h9 : ∀ c9 : Fin 9, ¬ ∃ X : Matrix 84 84, Z2KNonEmptyHook.Case9Residual c9 X)
    (hR00 : Z2R00Hook.NoR00Line0Min)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id :=
  conway_aut_trivial_of_hZ2
    (noInvolutionOneFixed_of_cases9_noR00Line0Min h9 hR00) A hA g hbij hiso

end Matrix99

#print axioms Matrix99.noInvolutionOneFixed_of_noKEdge_noR00
#print axioms Matrix99.noInvolutionOneFixed_of_noKEdge_noR00Line0Min
#print axioms Matrix99.noInvolutionOneFixed_of_cases9_noR00Line0Min
#print axioms Matrix99.conway_aut_trivial_of_noKEdge_noR00
#print axioms Matrix99.conway_aut_trivial_of_noKEdge_noR00Line0Min
#print axioms Matrix99.conway_aut_trivial_of_cases9_noR00Line0Min
