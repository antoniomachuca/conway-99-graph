/-
  Conway/Z7RootRefutations.lean
  Modular kernel-certified refutations of order-7 quotient roots.

  Each theorem refutes the existence of an exterior block matrix C
  whose row 0 equals a specific canonical root.

  Taxonomy Status: PROVED in Lean 4 kernel (0 sorry, [propext, Classical.choice, Quot.sound]).
-/

import Conway.Z7ExteriorBlock
import Conway.Z7ExteriorEncoding
import Conway.Z7ExteriorSymmetry

namespace Matrix99

/-- Canonical Root 3: (0, 0, 2, 0, 0, 2, 1, 1, 1, 1, 1, 3). -/
def root3 (j : Fin 12) : Nat :=
  match j.val with
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 2
  | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 3
  | _ => 0

/--
  Theorem: No exterior block solution has row 0 equal to Root 3.
  Direct proof via parity obstruction on column 6.
-/
theorem root3_unsat (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C)
    (h_row0 : ∀ j, C 0 j = root3 j) : False := by
  have h_symm := hC.1
  have h_sum := hC.2.2.2.1
  have h_bal := hC.2.2.2.2.1
  have h_tgt := hC.2.2.2.2.2
  have h_c0 : C 6 0 = 1 := by
    rw [h_symm 6 0, h_row0 6]; rfl
  have h_dot0 := h_tgt 6 0
  have h_sum6 := h_sum 6
  have h_bal6 := h_bal 6
  rw [sum12_def] at h_sum6 h_dot0
  have h_tgt60 : z7ExteriorTarget 6 0 = 12 := by decide
  rw [h_tgt60] at h_dot0
  have hr0 : C 0 0 = 0 := h_row0 0
  have hr1 : C 0 1 = 0 := h_row0 1
  have hr2 : C 0 2 = 2 := h_row0 2
  have hr3 : C 0 3 = 0 := h_row0 3
  have hr4 : C 0 4 = 0 := h_row0 4
  have hr5 : C 0 5 = 2 := h_row0 5
  have hr6 : C 0 6 = 1 := h_row0 6
  have hr7 : C 0 7 = 1 := h_row0 7
  have hr8 : C 0 8 = 1 := h_row0 8
  have hr9 : C 0 9 = 1 := h_row0 9
  have hr10 : C 0 10 = 1 := h_row0 10
  have hr11 : C 0 11 = 3 := h_row0 11
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11] at h_dot0
  omega

/-- Canonical Root 22: (2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 3). -/
def root22 (j : Fin 12) : Nat :=
  match j.val with
  | 0 => 2 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1
  | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 3
  | _ => 0

/--
  Theorem: No exterior block solution has row 0 equal to Root 22.
  Direct proof via quadratic lower-bound obstruction on column 11.
-/
theorem root22_unsat (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C)
    (h_row0 : ∀ j, C 0 j = root22 j) : False := by
  have h_symm := hC.1
  have h_bound := hC.2.1
  have h_diag := hC.2.2.1
  have h_sum := hC.2.2.2.1
  have h_bal := hC.2.2.2.2.1
  have h_tgt := hC.2.2.2.2.2
  have h_c0 : C 11 0 = 3 := by
    rw [h_symm 11 0, h_row0 11]; rfl
  have h_dot0 := h_tgt 11 0
  have h_sum11 := h_sum 11
  have h_bal11 := h_bal 11
  have h_diag11 := h_diag 11
  have h_quad := h_tgt 11 11
  rw [sum12_def] at h_sum11 h_dot0 h_quad
  have h_tgt11_0 : z7ExteriorTarget 11 0 = 12 := by decide
  have h_tgt11_11 : z7ExteriorTarget 11 11 = 24 := by decide
  rw [h_tgt11_0] at h_dot0
  rw [h_tgt11_11] at h_quad
  have hr0 : C 0 0 = 2 := h_row0 0
  have hr1 : C 0 1 = 0 := h_row0 1
  have hr2 : C 0 2 = 0 := h_row0 2
  have hr3 : C 0 3 = 0 := h_row0 3
  have hr4 : C 0 4 = 1 := h_row0 4
  have hr5 : C 0 5 = 1 := h_row0 5
  have hr6 : C 0 6 = 1 := h_row0 6
  have hr7 : C 0 7 = 1 := h_row0 7
  have hr8 : C 0 8 = 1 := h_row0 8
  have hr9 : C 0 9 = 1 := h_row0 9
  have hr10 : C 0 10 = 1 := h_row0 10
  have hr11 : C 0 11 = 3 := h_row0 11
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11] at h_dot0
  have hc11 : C 11 11 = 0 := by
    rcases h_diag11 with h0 | h2
    · exact h0
    · rw [h2] at h_dot0 h_sum11; omega
  rw [hc11] at h_quad h_sum11 h_dot0
  have hc3_cases : C 11 3 = 3 ∨ C 11 3 = 4 := by
    have b := h_bound 11 3
    omega
  rcases hc3_cases with h3_eq | h4_eq
  · have h12_cases : (C 11 1 = 0 ∧ C 11 2 = 3) ∨ (C 11 1 = 1 ∧ C 11 2 = 2) ∨
                     (C 11 1 = 2 ∧ C 11 2 = 1) ∨ (C 11 1 = 3 ∧ C 11 2 = 0) := by omega
    have h45_cases : (C 11 4 = 0 ∧ C 11 5 = 3) ∨ (C 11 4 = 1 ∧ C 11 5 = 2) ∨
                     (C 11 4 = 2 ∧ C 11 5 = 1) ∨ (C 11 4 = 3 ∧ C 11 5 = 0) := by omega
    rcases h12_cases with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h45_cases with ⟨b4, b5⟩ | ⟨b4, b5⟩ | ⟨b4, b5⟩ | ⟨b4, b5⟩ <;>
    { rw [h_c0, h3_eq, a1, a2, b4, b5] at h_quad; omega }
  · rw [h_c0, h4_eq] at h_quad
    omega

/-- Canonical Root 26: (2, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3). -/
def root26 (j : Fin 12) : Nat :=
  match j.val with
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 3
  | _ => 0

/--
  Theorem: No exterior block solution has row 0 equal to Root 26.
  Direct proof via quadratic lower-bound obstruction on column 11.
-/
theorem root26_unsat (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C)
    (h_row0 : ∀ j, C 0 j = root26 j) : False := by
  have h_symm := hC.1
  have h_bound := hC.2.1
  have h_diag := hC.2.2.1
  have h_sum := hC.2.2.2.1
  have h_bal := hC.2.2.2.2.1
  have h_tgt := hC.2.2.2.2.2
  have h_c0 : C 11 0 = 3 := by
    rw [h_symm 11 0, h_row0 11]; rfl
  have h_dot0 := h_tgt 11 0
  have h_sum11 := h_sum 11
  have h_bal11 := h_bal 11
  have h_diag11 := h_diag 11
  have h_quad := h_tgt 11 11
  rw [sum12_def] at h_sum11 h_dot0 h_quad
  have h_tgt11_0 : z7ExteriorTarget 11 0 = 12 := by decide
  have h_tgt11_11 : z7ExteriorTarget 11 11 = 24 := by decide
  rw [h_tgt11_0] at h_dot0
  rw [h_tgt11_11] at h_quad
  have hr0 : C 0 0 = 2 := h_row0 0
  have hr1 : C 0 1 = 0 := h_row0 1
  have hr2 : C 0 2 = 1 := h_row0 2
  have hr3 : C 0 3 = 1 := h_row0 3
  have hr4 : C 0 4 = 1 := h_row0 4
  have hr5 : C 0 5 = 1 := h_row0 5
  have hr6 : C 0 6 = 0 := h_row0 6
  have hr7 : C 0 7 = 0 := h_row0 7
  have hr8 : C 0 8 = 1 := h_row0 8
  have hr9 : C 0 9 = 1 := h_row0 9
  have hr10 : C 0 10 = 1 := h_row0 10
  have hr11 : C 0 11 = 3 := h_row0 11
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11] at h_dot0
  have hc11 : C 11 11 = 0 := by
    rcases h_diag11 with h0 | h2
    · exact h0
    · rw [h2] at h_dot0 h_sum11; omega
  rw [hc11] at h_quad h_sum11 h_dot0
  have h_zeros : C 11 1 = 0 ∧ C 11 2 = 0 ∧ C 11 8 = 0 ∧ C 11 9 = 0 ∧ C 11 10 = 0 := by
    omega
  obtain ⟨z1, z2, z8, z9, z10⟩ := h_zeros
  rw [h_c0, z1, z2, z8, z9, z10] at h_quad
  have h_c67 : C 11 6 + C 11 7 = 6 := by omega
  have h_c345 : C 11 3 + C 11 4 + C 11 5 = 3 := by omega
  have b6 := h_bound 11 6
  have b7 := h_bound 11 7
  have h67_cases : (C 11 6 = 2 ∧ C 11 7 = 4) ∨ (C 11 6 = 3 ∧ C 11 7 = 3) ∨ (C 11 6 = 4 ∧ C 11 7 = 2) := by
    omega
  rcases h67_cases with ⟨h6, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h7⟩ <;>
  { rw [h6, h7] at h_quad; omega }

end Matrix99

#print axioms Matrix99.root3_unsat
#print axioms Matrix99.root22_unsat
#print axioms Matrix99.root26_unsat
