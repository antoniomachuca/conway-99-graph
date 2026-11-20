/-
  Conway/TestZ2Q0Deg3.lean

  Checks for Conway/Z2Q0Deg3.lean (S1 and Theorem P′).

  * The main statements, restated against the upstream definitions (`FlipConway`, `K2`, `sB`,
    `inB`, `meetB`, `bs`), so that a later change of a statement fails here.
  * The hypothesis `KT` decoded: the edge-pairs 0, 1, 2 are {0,1}, {0,2}, {0,3}, and their
    representatives are {0, 2s}, {0, 2s+1} with s = c + 1.
  * The count behind S1: every edge-pair is disjoint from exactly ten edge-pairs, and every edge
    lies in exactly six.
  * Controls: the hypothesis of Theorem P′ alone is satisfiable (all-ones matrix), so the
    contradiction needs `FlipConway`; Theorem P (`noTwinEdge`) follows from Theorem P′.
  * The relabelling data: `ep0 s1 s2 s3` fixes edge 0 and sends 1, 2, 3 to s1, s2, s3, and
    `swb i c` lies over an edge-pair through edge 0.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.
-/
import Conway.Z2Q0Deg3

namespace Matrix99
namespace TestZ2Q0Deg3
open ConwayOrbit Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3

/-! ## The statements -/

/-- S1.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_sB_oneK : ∀ X : Matrix 84 84, FlipConway X → ∀ c : Fin 21, K2 X c →
    ∀ o : Fin 42, meetB c (bs o) = false → sB X o c = 1 :=
  fun _ hC _ hk _ hd => sB_oneK hC hk hd

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noKDeg3Edge0 :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∀ c : Fin 21, c.val < 3 → K2 X c :=
  noKDeg3Edge0

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noKDeg3 :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7) (c1 c2 c3 : Fin 21), FlipConway X ∧
      inB i c1 = true ∧ inB i c2 = true ∧ inB i c3 = true ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
      K2 X c1 ∧ K2 X c2 ∧ K2 X c3 :=
  noKDeg3

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noInvolution_iff_kdeg2 :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧
      ∀ (i : Fin 7) (c1 c2 c3 : Fin 21), inB i c1 = true → inB i c2 = true →
        inB i c3 = true → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 → ¬ (K2 X c1 ∧ K2 X c2 ∧ K2 X c3) :=
  noInvolution_iff_kdeg2

/-! ## The hypothesis, decoded -/

/-- The edge-pairs 0, 1, 2 are {0, 1}, {0, 2}, {0, 3}.
    PROVED (choice-free), axioms [propext]. -/
theorem KT_decode : ∀ c : Fin 21,
    c.val < 3 ↔ ((e1 c).val = 0 ∧ 1 ≤ (e2 c).val ∧ (e2 c).val ≤ 3) := by decide +kernel

/-- For c < 3 and s = c + 1, the representatives over c are {0, 2s} and {0, 2s+1}, and the twin
    of the second is {1, 2s}; `K2 X c` reads X {0, 2s} {0, 2s+1} + X {0, 2s} {1, 2s} = 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem KT_reps : ∀ c : Fin 21, c.val < 3 →
    nePair (rep (lo c)) = (0, 2 * (c.val + 1)) ∧
      nePair (rep (hi c)) = (0, 2 * (c.val + 1) + 1) ∧
      nePair (flip84 (rep (hi c))) = (1, 2 * (c.val + 1)) := by decide +kernel

/-- The count behind S1 (k = 14): each edge-pair is disjoint from ten edge-pairs, so the twenty
    orbits over them receive the row mass 2 · (12 - 2) = 20 of the two kind-2 orbits.
    PROVED (choice-free), axioms [propext]. -/
theorem disj_audit : ∀ c : Fin 21,
    sumFin (fun d : Fin 21 => if meetB d c = true then 0 else 1) = 10 := by decide +kernel

/-- Every edge lies in six edge-pairs.
    PROVED (choice-free), axioms [propext]. -/
theorem through_audit : ∀ i : Fin 7,
    sumFin (fun c : Fin 21 => if inB i c = true then 1 else 0) = 6 := by decide +kernel

/-! ## Controls -/

/-- Control: the hypothesis of Theorem P′ alone holds for the all-ones matrix.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem hyp_satisfiable : ∃ X : Matrix 84 84, ∀ c : Fin 21, c.val < 3 → K2 X c :=
  ⟨fun _ _ => 1, fun _ _ => rfl⟩

/-- Three distinct edge-pairs through each edge: the first three in index order. -/
def thr (i : Fin 7) (k : Nat) : Fin 21 := ((List.finRange 21).filter (fun c => inB i c)).getD k 0

/-- PROVED (choice-free), axioms [propext]. -/
theorem thr_data : ∀ i : Fin 7, inB i (thr i 0) = true ∧ inB i (thr i 1) = true ∧
    inB i (thr i 2) = true ∧ thr i 0 ≠ thr i 1 ∧ thr i 0 ≠ thr i 2 ∧ thr i 1 ≠ thr i 2 := by
  decide +kernel

/-- Theorem P again, as a corollary of Theorem P′.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwinEdge_of_deg3 :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7), FlipConway X ∧ ∀ c : Fin 21, inB i c = true → K2 X c :=
  fun ⟨X, i, hC, hK⟩ =>
    let d := thr_data i
    noKDeg3 ⟨X, i, thr i 0, thr i 1, thr i 2, hC, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
      d.2.2.2.2.2, hK _ d.1, hK _ d.2.1, hK _ d.2.2.1⟩

/-! ## The relabelling data -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem ep0_audit : ∀ s1 s2 s3 : Fin 7,
    (s1 ≠ 0 ∧ s2 ≠ 0 ∧ s3 ≠ 0 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3) →
    ep0 s1 s2 s3 0 = 0 ∧ ep0 s1 s2 s3 1 = s1 ∧ ep0 s1 s2 s3 2 = s2 ∧ ep0 s1 s2 s3 3 = s3 := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem swb_audit : ∀ i : Fin 7, ∀ c : Fin 21, inB i c = true → inB 0 (swb i c) = true := by
  decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem etr_audit : ∀ x y e : Fin 7,
    etr x y e = (if e = x then y else if e = y then x else e) := by decide +kernel

end TestZ2Q0Deg3
end Matrix99

#print axioms Matrix99.TestZ2Q0Deg3.stmt_sB_oneK
#print axioms Matrix99.TestZ2Q0Deg3.stmt_noKDeg3Edge0
#print axioms Matrix99.TestZ2Q0Deg3.stmt_noKDeg3
#print axioms Matrix99.TestZ2Q0Deg3.stmt_noInvolution_iff_kdeg2
#print axioms Matrix99.TestZ2Q0Deg3.KT_decode
#print axioms Matrix99.TestZ2Q0Deg3.KT_reps
#print axioms Matrix99.TestZ2Q0Deg3.disj_audit
#print axioms Matrix99.TestZ2Q0Deg3.through_audit
#print axioms Matrix99.TestZ2Q0Deg3.hyp_satisfiable
#print axioms Matrix99.TestZ2Q0Deg3.thr_data
#print axioms Matrix99.TestZ2Q0Deg3.noTwinEdge_of_deg3
#print axioms Matrix99.TestZ2Q0Deg3.ep0_audit
#print axioms Matrix99.TestZ2Q0Deg3.swb_audit
#print axioms Matrix99.TestZ2Q0Deg3.etr_audit
