/-
  Conway/TestZ2KTypeNoIso.lean

  Checks for Conway/Z2KTypeNoIso.lean (the no-isolated-line bridge of
  docs/hz2_paths/47_min_degree.md §1 and docs/hz2_paths/problem_K_ge_4.md).

  * The main statements, restated against the upstream definitions (`FlipConway`, `K2`,
    `bidx`, `Satisfiable`, `cnfZ2K`), so that a later change of a statement fails here.
  * The hypothesis decoded: `md1 g = true` iff every edge i has some s ≠ i with the bit at
    the edge-pair `bidx i s` set, and iff the computed degree of every edge is ≥ 1.
  * The kernel table audited: `bidx` is the pair through both edges and is symmetric, each
    edge lies in exactly 6 pairs, every `repTab` row has maximum degree ≤ 2 (Theorem P′
    consistency), and the rows that pass `md1` are exactly the ten of note 47 §1.
  * `#eval` the count of set bits and the degree profile of every row, so the data is
    visible in the build.

  Status: every theorem below is PROVED (choice-free); the docstrings record the exact axiom
  set printed by the `#print axioms` lines at the end of the file.
-/
import Conway.Z2KTypeNoIso

namespace Matrix99
namespace TestZ2KTypeNoIso
open ConwayOrbit Z2Block Z2Block.KType Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 ConwayCNF

/-! ## The statements, restated against the upstream definitions -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noInvolution_of_noIsoK :
    (∀ X : Matrix 84 84, FlipConway X →
      (∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ K2 X (bidx i s))) →
    (∀ r : Fin 29, r.val ∈ [13, 15, 19, 20, 22, 23, 24, 26, 27, 28] →
      ¬ Satisfiable (cnfZ2K r.val).2) →
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  exact fun h1 h2 => noInvolution_of_noIsoK h1 h2

/-- PROVED (choice-free), axioms [propext]. -/
theorem stmt_md1_mem :
    ∀ r : Fin 29, md1 (repTab.getD r.val []) = true →
      r.val ∈ [13, 15, 19, 20, 22, 23, 24, 26, 27, 28] :=
  md1_mem

/-- PROVED (choice-free), axioms [propext]. -/
theorem stmt_noIsoK {X : Matrix 84 84} :
    noIsoK X ↔ ∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ K2 X (bidx i s) :=
  Iff.rfl

/-! ## Sanity checks of the kernel table -/

/-- Row 0 (the empty graph, note 47 §1) has an isolated vertex: it fails `md1`.
    PROVED (choice-free), axioms [propext]. -/
theorem r00_fails : md1 (repTab.getD 0 []) = false :=
  md1_r00

/-- Row 28 (C7) has minimum degree 2: it passes `md1`.
    PROVED (choice-free), axioms [propext]. -/
theorem r28_passes : md1 (repTab.getD 28 []) = true :=
  md1_r28

/-- The rows that pass `md1` are exactly the ten of note 47 §1: r13, r15, r19, r20, r22,
    r23, r24, r26, r27, r28.  PROVED (choice-free), axioms [propext]. -/
theorem ten_rows :
    (List.range 29).filter (fun r => md1 (repTab.getD r [])) =
      [13, 15, 19, 20, 22, 23, 24, 26, 27, 28] := by
  decide +kernel

/-! ## The hypothesis decoded -/

/-- `bidx i s` is an edge-pair through both i and s, and does not depend on the order.
    PROVED (choice-free), axioms [propext]. -/
theorem bidx_in : ∀ i s : Fin 7,
    inB i (bidx i s) = true ∧ inB s (bidx i s) = true := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem bidx_symm : ∀ i s : Fin 7, bidx i s = bidx s i := by
  decide +kernel

/-- Three concrete pairs: {0, 1} = c0, {2, 6} = c14, {5, 6} = c20.
    PROVED (choice-free), axioms [propext]. -/
theorem pair_decode :
    (bidx (f7 0) (f7 1)).val = 0 ∧ (bidx (f7 2) (f7 6)).val = 14 ∧
      (bidx (f7 5) (f7 6)).val = 20 := by
  decide

/-- Every edge lies in exactly 6 of the 21 edge-pairs.
    PROVED (choice-free), axioms [propext]. -/
theorem edge_pairs : ∀ i : Fin 7,
    (List.finRange 21).countP (fun c => inB i c) = 6 := by
  decide +kernel

/-- `md1 g = true` iff every edge i has some s ≠ i with the bit at `bidx i s` set.  The
    Bool form of `noIsoK` on K-vectors.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem md1_iff_bits (g : List Bool) :
    md1 g = true ↔
      ∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ nth g (bidx i s).val = true := by
  constructor
  · intro h
    unfold md1 at h
    rw [List.all_eq_true] at h
    intro i
    have hi := h i (List.mem_finRange i)
    rw [List.any_eq_true] at hi
    obtain ⟨s, _, hb⟩ := hi
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
    refine ⟨s, ?_, h2⟩
    intro heq
    have hv : i.val = s.val := congrArg Fin.val heq.symm
    have hbe : (i.val == s.val) = true := by
      rw [hv]
      exact beq_iff_eq.mpr rfl
    rw [hbe] at h1
    exact Bool.noConfusion h1
  · intro h
    unfold md1
    rw [List.all_eq_true]
    intro i _
    obtain ⟨s, hsi, hb⟩ := h i
    rw [List.any_eq_true]
    refine ⟨s, List.mem_finRange s, ?_⟩
    cases hbi : (i.val == s.val) with
    | true => exact absurd (Fin.ext (beq_iff_eq.mp hbi)).symm hsi
    | false =>
        rw [Bool.not_false, Bool.true_and]
        exact hb

/-! ## The degree profile -/

/-- The degree of edge i in the graph of the 21-bit K-vector g.
    `degAt i g` counts the set bits at edge-pairs through i. -/
def degAt (i : Nat) (g : List Bool) : Nat :=
  (List.finRange 21).countP (fun c => inB (f7 i) c && nth g c.val)

/-- `md1` is the minimum-degree ≥ 1 condition: a row passes `md1` iff every edge has
    computed degree ≥ 1.  PROVED (choice-free), axioms [propext]. -/
theorem md1_iff_mindeg : ∀ r : Fin 29,
    md1 (repTab.getD r.val []) = true ↔
      ∀ i : Fin 7, 1 ≤ degAt i.val (repTab.getD r.val []) := by
  decide +kernel

/-- Every row of `repTab` has maximum degree ≤ 2, the field of types left by Theorem P′
    (`Z2Q0Deg3.noKDeg3`).  PROVED (choice-free), axioms [propext]. -/
theorem rows_maxdeg : ∀ r : Fin 29, ∀ i : Fin 7,
    degAt i.val (repTab.getD r.val []) ≤ 2 := by
  decide +kernel

/-! ## The data, visible in the build -/

/- The count of kind-2 bits and the degree profile [edge 0, …, edge 6] of every row. -/
#eval (List.range 29).map (fun r =>
  (r, (repTab.getD r []).count true, (List.range 7).map (fun i => degAt i (repTab.getD r []))))

/- The rows of minimum degree ≥ 1. -/
#eval (List.range 29).filter (fun r => md1 (repTab.getD r []))

end TestZ2KTypeNoIso
end Matrix99

#print axioms Matrix99.TestZ2KTypeNoIso.stmt_noInvolution_of_noIsoK
#print axioms Matrix99.TestZ2KTypeNoIso.stmt_md1_mem
#print axioms Matrix99.TestZ2KTypeNoIso.stmt_noIsoK
#print axioms Matrix99.TestZ2KTypeNoIso.r00_fails
#print axioms Matrix99.TestZ2KTypeNoIso.r28_passes
#print axioms Matrix99.TestZ2KTypeNoIso.ten_rows
#print axioms Matrix99.TestZ2KTypeNoIso.bidx_in
#print axioms Matrix99.TestZ2KTypeNoIso.bidx_symm
#print axioms Matrix99.TestZ2KTypeNoIso.pair_decode
#print axioms Matrix99.TestZ2KTypeNoIso.edge_pairs
#print axioms Matrix99.TestZ2KTypeNoIso.md1_iff_bits
#print axioms Matrix99.TestZ2KTypeNoIso.md1_iff_mindeg
#print axioms Matrix99.TestZ2KTypeNoIso.rows_maxdeg
