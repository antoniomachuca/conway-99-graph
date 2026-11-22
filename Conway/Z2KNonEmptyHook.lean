/-
  Conway/Z2KNonEmptyHook.lean

  hZ2 from the K ≠ ∅ exclusion and the K = ∅ exclusion (2026-11-22, note 77).

  * `NoKEdge`: no flip-invariant Conway residual has a kind-2 base (an edge c with
    `Q X (lo c) (hi c) = 2`). This is the claim of the K ≠ ∅ dual run (note 77): all K-types
    r01–r28 at once. It is a hypothesis here. Its status is COMPUTATIONALLY VERIFIED, not PROVED.
  * `Case9Residual c9 X`: X is a residual in canonical case c9 of `cases9Data` (the cases the
    catalog-B run searched), in the form produced by `exists_canonical_case9`.
  * `noKEdge_of_cases9`: if no case has a residual, `NoKEdge` holds.
  * `noInvolution_of_noKEdge_noKE`: `NoKEdge` and the K = ∅ exclusion give hZ2.
  * `noInvolution_of_noKEdge_cnfKE`, `noInvolution_of_cases9_cnfKE`: the same, with the K = ∅
    exclusion given by refutations of the 12 subcase CNFs `cnfKE tailKE c` (Z2KTypeV2).

  These are implications: no CNF is refuted and no search is checked here. hZ2 stays PENDING.
  Status: PROVED (choice-free) as implications where the `#print axioms` line is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2KNonEmptyGlue
import Conway.Z2KTypeV2

namespace Matrix99
namespace Z2KNonEmptyHook
open ConwayOrbit ConwayCNF Z2Quotient Z2Block Z2TwoTwin Z2KNonEmptyData Z2KNonEmptyGlue
open Z2KNonEmptyReduction
open Z2Block.KEmpty Z2Block.KTypeV2

/-- No flip-invariant Conway residual has a kind-2 base. -/
def NoKEdge : Prop := ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∃ c : Fin 21, K2 X c

/-- X is a flip-invariant Conway residual in canonical case `c9` of `cases9Data`:
    the K-edge at (o0, o1), A given by the case, η = Sg o0 on A given by the case. -/
def Case9Residual (c9 : Fin 9) (X : Matrix 84 84) : Prop :=
  FlipConway X ∧
  Z2Quotient.Q X o0 o1 = 2 ∧
  Z2Quotient.Sg X o0 o1 = 0 ∧
  (∀ i : Fin 20, Z2Quotient.Q X o0 ⟨22 + i.val, (Nat.add_lt_add_left i.isLt 22 : 22 + i.val < 22 + 20)⟩ = 1 ↔
    (22 + i.val) ∈ canA9.getD (cases9Data.getD c9.val (0, [])).1 []) ∧
  ((canA9.getD (cases9Data.getD c9.val (0, [])).1 []).map
    (fun o => if h : o < 42 then Z2Quotient.Sg X o0 ⟨o, h⟩ else 0) =
    (cases9Data.getD c9.val (0, [])).2)

/-- PROVED (choice-free) as an implication. -/
theorem noKEdge_of_cases9 (h9 : ∀ c9 : Fin 9, ¬ ∃ X : Matrix 84 84, Case9Residual c9 X) :
    NoKEdge := fun ⟨_, hC, hK⟩ =>
  let ⟨X', c9, hX'⟩ := exists_canonical_case9 hC hK
  h9 c9 ⟨X', hX'⟩

/-- PROVED (choice-free) as an implication. -/
theorem noInvolution_of_noKEdge_noKE (hK : NoKEdge)
    (hE : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KE X) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  rintro ⟨X, hX, hinv⟩
  have hC : FlipConway X := ⟨hX, hinv⟩
  exact hE ⟨X, hC, fun c hc => hK ⟨X, hC, c, hc⟩⟩

/-- PROVED (choice-free) as an implication. -/
theorem noInvolution_of_noKEdge_cnfKE (hK : NoKEdge)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noKEdge_noKE hK (noKE_of_cnf tailKE (fun _ hC hE => tailKE_eval hC hE) hE)

/-- PROVED (choice-free) as an implication. -/
theorem noInvolution_of_cases9_cnfKE
    (h9 : ∀ c9 : Fin 9, ¬ ∃ X : Matrix 84 84, Case9Residual c9 X)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noKEdge_cnfKE (noKEdge_of_cases9 h9) hE

end Z2KNonEmptyHook
end Matrix99

#print axioms Matrix99.Z2KNonEmptyHook.noKEdge_of_cases9
#print axioms Matrix99.Z2KNonEmptyHook.noInvolution_of_noKEdge_noKE
#print axioms Matrix99.Z2KNonEmptyHook.noInvolution_of_noKEdge_cnfKE
#print axioms Matrix99.Z2KNonEmptyHook.noInvolution_of_cases9_cnfKE
