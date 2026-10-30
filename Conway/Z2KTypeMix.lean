/-
  Conway/Z2KTypeMix.lean

  A model of the v2 K-type CNF `cnfZ2K2 r` is a model of the v1 CNF `cnfZ2K r`.
  v2 is baseNP ++ cutAll ++ (the G3/G1 cuts) ++ (the K2/P0 clauses) ++ kUnits g, and v1 is
  baseNP ++ cutAll ++ kUnits g.  The extra clauses sit in the middle, so `unsat_append` does
  not apply.

  `noInvolution_of_ktype_mixed`: hZ2 from, for each r = 1..28, a refutation of v1 or of v2,
  together with the 12 K = ∅ subcase CNFs.
  `noInvolution_of_ktype_mixed_cubes`: the same, with the 456 K = ∅ cubes in place of those
  12 CNFs.

  Implications only.  No CNF is refuted here, and hZ2 stays PENDING.

  Status: PROVED (choice-free) where the `#print axioms` line is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2KEmptyCubes

namespace Matrix99
open ConwayCNF

namespace Z2Block
namespace KTypeMix
open KType KTypeV2 KEmpty KEmptyCubes

/-- A refutation of v1 is a refutation of v2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem unsat_v2_of_v1 (r : Nat) :
    ¬ Satisfiable (cnfZ2K r).2 → ¬ Satisfiable (cnfZ2K2 r).2 := by
  intro h ⟨τ, hτ⟩
  apply h
  refine ⟨τ, ?_⟩
  unfold cnfZ2K2 cutV2 typeTail at hτ
  dsimp only at hτ
  rw [evalCNF_append, Bool.and_eq_true] at hτ
  obtain ⟨hLeft, hTail⟩ := hτ
  rw [evalCNF_append, Bool.and_eq_true] at hLeft
  obtain ⟨hb, hCut⟩ := hLeft
  rw [evalCNF_append, Bool.and_eq_true] at hCut
  obtain ⟨hBC, _hD⟩ := hCut
  rw [evalCNF_append, Bool.and_eq_true] at hBC
  obtain ⟨hc, _hC⟩ := hBC
  rw [evalCNF_append, Bool.and_eq_true] at hTail
  obtain ⟨_hEF, hk⟩ := hTail
  unfold cnfZ2K
  dsimp only
  rw [evalCNF_append, evalCNF_append, hb, hc, hk]
  rfl

/-- hZ2 from, for each r = 1..28, a refutation of `cnfZ2K r` or of `cnfZ2K2 r`, and from
    refutations of the 12 K = ∅ subcase CNFs `cnfKE tailKE c`.  An implication.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨ ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_cnfs_v2 (fun r hr => (hK r hr).elim (unsat_v2_of_v1 r.val) id) hE

/-- The same bridge, with the 456 K = ∅ cubes in place of the 12 subcase CNFs.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_mixed_cubes
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨ ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_kempty_cubes
    (fun r hr => (hK r hr).elim (unsat_v2_of_v1 r.val) id) hE

end KTypeMix
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KTypeMix.unsat_v2_of_v1
#print axioms Matrix99.Z2Block.KTypeMix.noInvolution_of_ktype_mixed
#print axioms Matrix99.Z2Block.KTypeMix.noInvolution_of_ktype_mixed_cubes
