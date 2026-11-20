/-
  Conway/Z2KTypeV2.lean

  The v2 K-type family (docs/hz2_paths/32_ktype_v2.md §3).  Every file is base + shared tail +
  type part:

    cnfZ2K2 r = baseNP ++ cutV2 ++ typeTail repTab[r]                       (r = 1..28)
    cnfKE tailKE c = baseNP ++ cutV2 ++ typeTail repTab[0] ++ partUnits c   (c ∈ remainingSubcases10)

  with `cutV2 = cutAll ++ g3Clauses ++ g1Clauses` (v1 cuts, G3/P1, G1) and
  `typeTail g = kTA g ++ p0Clauses g ++ kUnits g` (K2 forces both orientations, P0, the
  kind-2 bits).  The v1 files (Conway/Z2KType.lean) are unchanged.

  `noInvolution_of_ktype_cnfs_v2`: refutations of the 28 non-empty v2 types and of the 12
  K = ∅ subcase CNFs give hZ2.  An implication: none of the 40 CNFs has been refuted, and hZ2
  stays PENDING.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].
-/
import Conway.Z2KEmptySplit
import Conway.Z2CnfCuts3

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace KTypeV2
open KType KEmpty Cuts Cuts2 Cuts3

variable {X : Matrix 84 84}

/-- The shared tail of v2. -/
def cutV2 : CNF := cutAll ++ g3Clauses ++ g1Clauses

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cutV2_eval (hC : FlipConway X) : evalCNF (tau X) cutV2 = true := by
  unfold cutV2
  rw [evalCNF_append, evalCNF_append, cutAll_eval hC, g3_eval hC, g1_eval hC]
  rfl

/-- The part of a v2 file that depends on the K-vector g. -/
def typeTail (g : List Bool) : CNF := kTA g ++ p0Clauses g ++ kUnits g

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem typeTail_eval (hC : FlipConway X) : evalCNF (tau X) (typeTail (kvec X)) = true := by
  unfold typeTail
  rw [evalCNF_append, evalCNF_append, kTA_eval hC, p0_eval hC, kUnits_eval hC]
  rfl

/-- The v2 residual CNF of K-type r. -/
def cnfZ2K2 (r : Nat) : Nat × CNF := (nvarsK, baseNP ++ cutV2 ++ typeTail (KType.repTab.getD r []))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2K2_sound {Y : Matrix 84 84} (hC : FlipConway Y) {r : Nat}
    (e : kvec Y = KType.repTab.getD r []) : Satisfiable (cnfZ2K2 r).2 := by
  refine ⟨tau Y, ?_⟩
  show evalCNF (tau Y) (baseNP ++ cutV2 ++ typeTail (KType.repTab.getD r [])) = true
  rw [evalCNF_append, evalCNF_append, baseNP_eval hC, cutV2_eval hC, ← e, typeTail_eval hC]
  rfl

/-- The tail of the 12 K = ∅ subcase CNFs. -/
def tailKE : CNF := cutV2 ++ typeTail (KType.repTab.getD 0 [])

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tailKE_eval (hC : FlipConway X) (hE : KE X) : evalCNF (tau X) tailKE = true := by
  unfold tailKE
  rw [evalCNF_append, cutV2_eval hC, ← kvec_of_ke hE, typeTail_eval hC]
  rfl

/-- hZ2 from refutations of the 28 non-empty v2 K-type CNFs `cnfZ2K2 r` (r = 1..28) and of the
    12 K = ∅ subcase CNFs `cnfKE tailKE c` (c ∈ `remainingSubcases10`).  An implication: none
    of these 40 CNFs has been refuted.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_cnfs_v2
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_split (fun r => (cnfZ2K2 r).2) (fun _ _ hY e => cnfZ2K2_sound hY e) tailKE
    (fun _ hC hE => tailKE_eval hC hE) hK hE

end KTypeV2
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KTypeV2.cutV2_eval
#print axioms Matrix99.Z2Block.KTypeV2.typeTail_eval
#print axioms Matrix99.Z2Block.KTypeV2.cnfZ2K2_sound
#print axioms Matrix99.Z2Block.KTypeV2.tailKE_eval
#print axioms Matrix99.Z2Block.KTypeV2.noInvolution_of_ktype_cnfs_v2
