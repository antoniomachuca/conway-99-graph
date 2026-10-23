/-
  Conway/TestZ2NoTwinEdge.lean

  Checks for Conway/Z2NoTwinEdge.lean (Theorem P).

  * The main statements, restated against the upstream definitions (`FlipConway`, `inB`, `K2`,
    `PairAt`, `twinPair`), so that a later change of a statement fails here.
  * The hypothesis decoded: the six edge-pairs through edge 0 are c = 0..5, and for s = e2 c,
    `K2 X c` reads X {0, 2s} {0, 2s+1} + X {0, 2s} {1, 2s} = 2.
  * A control: the twin hypothesis alone is satisfiable (all-ones matrix), so the contradiction
    needs `FlipConway`.
  * The auxiliary data of the proof agree with the notation of
    docs/hz2_paths/11_sparse_cubes.md §1: W, the six vertices {0, z} with z ∈ 2..7, E3,
    e_T(v) = |base(v) ∩ {1, 2, 3}|, and swapE i exchanging the edges 0 and i.

  Status: every theorem below is PROVED (choice-free); its docstring records the exact axiom
  set printed by the `#print axioms` lines at the end of the file.
-/
import Conway.Z2NoTwinEdge

namespace Matrix99
namespace TestZ2NoTwinEdge
open ConwayOrbit Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge

/-! ## The statements -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noTwinEdge :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7), FlipConway X ∧ ∀ c : Fin 21, inB i c = true → K2 X c :=
  noTwinEdge

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noTwinEdge0 :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∀ c : Fin 21, inB 0 c = true → K2 X c :=
  noTwinEdge0

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noTwin0 :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧
      ∀ j : Fin 84, pin 0 j = 1 → X j (twinPair j) = 1 ∧ X j (flip84 (twinPair j)) = 1 :=
  noTwin0

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noInvolution_iff_q0 :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧
      ∀ i : Fin 7, ¬ ∀ c : Fin 21, inB i c = true → K2 X c :=
  noInvolution_iff_q0

/-! ## The hypothesis, decoded -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem through0 : ∀ c : Fin 21, inB 0 c = true ↔ c.val < 6 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem k2_decode : ∀ c : Fin 21, inB 0 c = true →
    nePair (rep (lo c)) = (0, 2 * (e2 c).val) ∧
      nePair (rep (hi c)) = (0, 2 * (e2 c).val + 1) ∧
      nePair (flip84 (rep (hi c))) = (1, 2 * (e2 c).val) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twinPair_decode : ∀ j : Fin 84, pin 0 j = 1 →
    (nePair (twinPair j)).1 = 0 ∧ (nePair (twinPair j)).2 = twin14 (nePair j).2 ∧
      nePair (flip84 (twinPair j)) = (1, (nePair j).2) := by decide +kernel

/-- Control: the hypothesis alone holds for the all-ones matrix.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem hyp_satisfiable : ∃ X : Matrix 84 84, ∀ c : Fin 21, inB 0 c = true → K2 X c :=
  ⟨fun _ _ => 1, fun _ _ => rfl⟩

/-! ## The auxiliary data -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem W_audit : ∀ v : Fin 84, inW v = 1 ↔ (pin 0 v = 0 ∧ pin 1 v = 0) := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem W_card : sumFin (fun v : Fin 84 => inW v) = 60 := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem tA_audit : ∀ j : Fin 84,
    tA j = 1 ↔ ((nePair j).1 = 0 ∧ 2 ≤ (nePair j).2 ∧ (nePair j).2 ≤ 7) := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem E3_audit : ∀ v : Fin 84, ne3 v = 0 ↔
    (nePair v = (2, 4) ∨ nePair v = (3, 5) ∨ nePair v = (2, 6) ∨ nePair v = (3, 7) ∨
      nePair v = (4, 6) ∨ nePair v = (5, 7)) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem eT_audit : ∀ v : Fin 84, inW v = 1 →
    eT v = (if 1 ≤ (nePair v).1 / 2 ∧ (nePair v).1 / 2 ≤ 3 then 1 else 0) +
      (if 1 ≤ (nePair v).2 / 2 ∧ (nePair v).2 / 2 ≤ 3 then 1 else 0) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swapE_audit : ∀ i : Fin 7, ∀ a : Fin 14,
    (swapE i a).val % 2 = a.val % 2 ∧
      (swapE i a).val / 2 =
        (if a.val / 2 = 0 then i.val else if a.val / 2 = i.val then 0 else a.val / 2) := by
  decide +kernel

end TestZ2NoTwinEdge
end Matrix99

#print axioms Matrix99.TestZ2NoTwinEdge.stmt_noTwinEdge
#print axioms Matrix99.TestZ2NoTwinEdge.stmt_noTwinEdge0
#print axioms Matrix99.TestZ2NoTwinEdge.stmt_noTwin0
#print axioms Matrix99.TestZ2NoTwinEdge.stmt_noInvolution_iff_q0
#print axioms Matrix99.TestZ2NoTwinEdge.through0
#print axioms Matrix99.TestZ2NoTwinEdge.k2_decode
#print axioms Matrix99.TestZ2NoTwinEdge.twinPair_decode
#print axioms Matrix99.TestZ2NoTwinEdge.hyp_satisfiable
#print axioms Matrix99.TestZ2NoTwinEdge.W_audit
#print axioms Matrix99.TestZ2NoTwinEdge.W_card
#print axioms Matrix99.TestZ2NoTwinEdge.tA_audit
#print axioms Matrix99.TestZ2NoTwinEdge.E3_audit
#print axioms Matrix99.TestZ2NoTwinEdge.eT_audit
#print axioms Matrix99.TestZ2NoTwinEdge.swapE_audit
