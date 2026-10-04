/-
  Conway/Z7ExteriorSymmetry.lean
  Formal certified symmetry reduction for the 12x12 exterior block equations.

  Permutations of indices within the three blocks:
    B1 = {0, 1, 2}
    B2 = {3, 4, 5}
    B3 = {6, 7, 8, 9, 10, 11}
  strictly preserve:
    - z7ExteriorLeft
    - z7ExteriorTarget
    - ExteriorEquations predicate

  The 8 adjacent transpositions fixing index 0:
    (1,2), (3,4), (4,5), (6,7), (7,8), (8,9), (9,10), (10,11)
  generate the full sorting group S_2 x S_3 x S_6 on the entries of row 0.

  Taxonomy Status: PROVED in Lean 4 kernel (0 sorry, [propext, Quot.sound]).
-/

import Conway.Z7ExteriorBlock
import Conway.Z7ExteriorEncoding

namespace Matrix99

def swap12 (u v : Fin 12) (x : Fin 12) : Fin 12 :=
  if x = u then v else if x = v then u else x

theorem swap12_involutive (u v : Fin 12) (x : Fin 12) :
    swap12 u v (swap12 u v x) = x := by
  revert u v x; decide

theorem swap12_preserves_left (u v : Fin 12) (h : z7ExteriorLeft u = z7ExteriorLeft v) (x : Fin 12) :
    z7ExteriorLeft (swap12 u v x) = z7ExteriorLeft x := by
  revert u v x; decide

theorem swap12_preserves_target (u v : Fin 12) (h : z7ExteriorLeft u = z7ExteriorLeft v) (i j : Fin 12) :
    z7ExteriorTarget (swap12 u v i) (swap12 u v j) = z7ExteriorTarget i j := by
  revert u v i j; decide

def swap_matrix (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat) : Fin 12 → Fin 12 → Nat :=
  fun i j => C (swap12 u v i) (swap12 u v j)

theorem swap_matrix_symm (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat) (h_symm : ∀ i j, C i j = C j i) :
    ∀ i j, swap_matrix u v C i j = swap_matrix u v C j i := by
  intro i j
  exact h_symm (swap12 u v i) (swap12 u v j)

theorem swap_matrix_bound (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat) (h_bd : ∀ i j, C i j ≤ 4) :
    ∀ i j, swap_matrix u v C i j ≤ 4 := by
  intro i j
  exact h_bd (swap12 u v i) (swap12 u v j)

theorem swap_matrix_diag (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat) (h_diag : ∀ i, C i i = 0 ∨ C i i = 2) :
    ∀ i, swap_matrix u v C i i = 0 ∨ swap_matrix u v C i i = 2 := by
  intro i
  exact h_diag (swap12 u v i)

theorem sum12_def (f : Fin 12 → Nat) :
    sum12 f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) := by
  rfl

theorem swap_matrix_row_sum (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat)
    (h_swap : ∀ f, sum12 (fun j => f (swap12 u v j)) = sum12 f)
    (h_sum : ∀ i, sum12 (C i) = 12) :
    ∀ i, sum12 (swap_matrix u v C i) = 12 := by
  intro i
  change sum12 (fun j => C (swap12 u v i) (swap12 u v j)) = 12
  rw [h_swap (C (swap12 u v i))]
  exact h_sum (swap12 u v i)

theorem swap_matrix_target (u v : Fin 12) (C : Fin 12 → Fin 12 → Nat)
    (h_block : z7ExteriorLeft u = z7ExteriorLeft v)
    (h_swap : ∀ f, sum12 (fun j => f (swap12 u v j)) = sum12 f)
    (h_tgt : ∀ i j, sum12 (fun k => C i k * C j k) + C i j = z7ExteriorTarget i j) :
    ∀ i j, sum12 (fun k => swap_matrix u v C i k * swap_matrix u v C j k) + swap_matrix u v C i j = z7ExteriorTarget i j := by
  intro i j
  dsimp [swap_matrix]
  have h_sum_k : sum12 (fun k => C (swap12 u v i) (swap12 u v k) * C (swap12 u v j) (swap12 u v k)) =
                 sum12 (fun k => C (swap12 u v i) k * C (swap12 u v j) k) := by
    exact h_swap (fun k => C (swap12 u v i) k * C (swap12 u v j) k)
  rw [h_sum_k]
  have h_orig := h_tgt (swap12 u v i) (swap12 u v j)
  rw [h_orig]
  exact swap12_preserves_target u v h_block i j

theorem swap_row0 (u v : Fin 12) (hu : u ≠ 0) (hv : v ≠ 0) (C : Fin 12 → Fin 12 → Nat) (j : Fin 12) :
    swap_matrix u v C 0 j = C 0 (swap12 u v j) := by
  dsimp [swap_matrix, swap12]
  have h_not_u : (0 : Fin 12) ≠ u := Ne.symm hu
  have h_not_v : (0 : Fin 12) ≠ v := Ne.symm hv
  have h_if1 : (if (0 : Fin 12) = u then v else if (0 : Fin 12) = v then u else (0 : Fin 12)) = (0 : Fin 12) := by
    rw [if_neg h_not_u, if_neg h_not_v]
  rw [h_if1]

theorem sum12_swap_1_2 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 1 2 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_1_2 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 1 2 C i 0 + swap_matrix 1 2 C i 1 + swap_matrix 1 2 C i 2 =
         swap_matrix 1 2 C i 3 + swap_matrix 1 2 C i 4 + swap_matrix 1 2 C i 5 := by
  intro i
  change C (swap12 1 2 i) (swap12 1 2 0) + C (swap12 1 2 i) (swap12 1 2 1) + C (swap12 1 2 i) (swap12 1 2 2) =
         C (swap12 1 2 i) (swap12 1 2 3) + C (swap12 1 2 i) (swap12 1 2 4) + C (swap12 1 2 i) (swap12 1 2 5)
  have h0 : swap12 1 2 0 = 0 := rfl
  have h1 : swap12 1 2 1 = 2 := rfl
  have h2 : swap12 1 2 2 = 1 := rfl
  have h3 : swap12 1 2 3 = 3 := rfl
  have h4 : swap12 1 2 4 = 4 := rfl
  have h5 : swap12 1 2 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 1 2 i)
  omega

theorem swap_exterior_equations_1_2 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 1 2 C) := by
  refine ⟨swap_matrix_symm 1 2 C hC.1,
          swap_matrix_bound 1 2 C hC.2.1,
          swap_matrix_diag 1 2 C hC.2.2.1,
          swap_matrix_row_sum 1 2 C sum12_swap_1_2 hC.2.2.2.1,
          swap_matrix_balance_1_2 C hC.2.2.2.2.1,
          swap_matrix_target 1 2 C (by decide) sum12_swap_1_2 hC.2.2.2.2.2⟩

theorem sum12_swap_3_4 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 3 4 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_3_4 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 3 4 C i 0 + swap_matrix 3 4 C i 1 + swap_matrix 3 4 C i 2 =
         swap_matrix 3 4 C i 3 + swap_matrix 3 4 C i 4 + swap_matrix 3 4 C i 5 := by
  intro i
  change C (swap12 3 4 i) (swap12 3 4 0) + C (swap12 3 4 i) (swap12 3 4 1) + C (swap12 3 4 i) (swap12 3 4 2) =
         C (swap12 3 4 i) (swap12 3 4 3) + C (swap12 3 4 i) (swap12 3 4 4) + C (swap12 3 4 i) (swap12 3 4 5)
  have h0 : swap12 3 4 0 = 0 := rfl
  have h1 : swap12 3 4 1 = 1 := rfl
  have h2 : swap12 3 4 2 = 2 := rfl
  have h3 : swap12 3 4 3 = 4 := rfl
  have h4 : swap12 3 4 4 = 3 := rfl
  have h5 : swap12 3 4 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 3 4 i)
  omega

theorem swap_exterior_equations_3_4 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 3 4 C) := by
  refine ⟨swap_matrix_symm 3 4 C hC.1,
          swap_matrix_bound 3 4 C hC.2.1,
          swap_matrix_diag 3 4 C hC.2.2.1,
          swap_matrix_row_sum 3 4 C sum12_swap_3_4 hC.2.2.2.1,
          swap_matrix_balance_3_4 C hC.2.2.2.2.1,
          swap_matrix_target 3 4 C (by decide) sum12_swap_3_4 hC.2.2.2.2.2⟩

theorem sum12_swap_4_5 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 4 5 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_4_5 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 4 5 C i 0 + swap_matrix 4 5 C i 1 + swap_matrix 4 5 C i 2 =
         swap_matrix 4 5 C i 3 + swap_matrix 4 5 C i 4 + swap_matrix 4 5 C i 5 := by
  intro i
  change C (swap12 4 5 i) (swap12 4 5 0) + C (swap12 4 5 i) (swap12 4 5 1) + C (swap12 4 5 i) (swap12 4 5 2) =
         C (swap12 4 5 i) (swap12 4 5 3) + C (swap12 4 5 i) (swap12 4 5 4) + C (swap12 4 5 i) (swap12 4 5 5)
  have h0 : swap12 4 5 0 = 0 := rfl
  have h1 : swap12 4 5 1 = 1 := rfl
  have h2 : swap12 4 5 2 = 2 := rfl
  have h3 : swap12 4 5 3 = 3 := rfl
  have h4 : swap12 4 5 4 = 5 := rfl
  have h5 : swap12 4 5 5 = 4 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 4 5 i)
  omega

theorem swap_exterior_equations_4_5 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 4 5 C) := by
  refine ⟨swap_matrix_symm 4 5 C hC.1,
          swap_matrix_bound 4 5 C hC.2.1,
          swap_matrix_diag 4 5 C hC.2.2.1,
          swap_matrix_row_sum 4 5 C sum12_swap_4_5 hC.2.2.2.1,
          swap_matrix_balance_4_5 C hC.2.2.2.2.1,
          swap_matrix_target 4 5 C (by decide) sum12_swap_4_5 hC.2.2.2.2.2⟩

theorem sum12_swap_6_7 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 6 7 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_6_7 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 6 7 C i 0 + swap_matrix 6 7 C i 1 + swap_matrix 6 7 C i 2 =
         swap_matrix 6 7 C i 3 + swap_matrix 6 7 C i 4 + swap_matrix 6 7 C i 5 := by
  intro i
  change C (swap12 6 7 i) (swap12 6 7 0) + C (swap12 6 7 i) (swap12 6 7 1) + C (swap12 6 7 i) (swap12 6 7 2) =
         C (swap12 6 7 i) (swap12 6 7 3) + C (swap12 6 7 i) (swap12 6 7 4) + C (swap12 6 7 i) (swap12 6 7 5)
  have h0 : swap12 6 7 0 = 0 := rfl
  have h1 : swap12 6 7 1 = 1 := rfl
  have h2 : swap12 6 7 2 = 2 := rfl
  have h3 : swap12 6 7 3 = 3 := rfl
  have h4 : swap12 6 7 4 = 4 := rfl
  have h5 : swap12 6 7 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 6 7 i)
  omega

theorem swap_exterior_equations_6_7 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 6 7 C) := by
  refine ⟨swap_matrix_symm 6 7 C hC.1,
          swap_matrix_bound 6 7 C hC.2.1,
          swap_matrix_diag 6 7 C hC.2.2.1,
          swap_matrix_row_sum 6 7 C sum12_swap_6_7 hC.2.2.2.1,
          swap_matrix_balance_6_7 C hC.2.2.2.2.1,
          swap_matrix_target 6 7 C (by decide) sum12_swap_6_7 hC.2.2.2.2.2⟩

theorem sum12_swap_7_8 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 7 8 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_7_8 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 7 8 C i 0 + swap_matrix 7 8 C i 1 + swap_matrix 7 8 C i 2 =
         swap_matrix 7 8 C i 3 + swap_matrix 7 8 C i 4 + swap_matrix 7 8 C i 5 := by
  intro i
  change C (swap12 7 8 i) (swap12 7 8 0) + C (swap12 7 8 i) (swap12 7 8 1) + C (swap12 7 8 i) (swap12 7 8 2) =
         C (swap12 7 8 i) (swap12 7 8 3) + C (swap12 7 8 i) (swap12 7 8 4) + C (swap12 7 8 i) (swap12 7 8 5)
  have h0 : swap12 7 8 0 = 0 := rfl
  have h1 : swap12 7 8 1 = 1 := rfl
  have h2 : swap12 7 8 2 = 2 := rfl
  have h3 : swap12 7 8 3 = 3 := rfl
  have h4 : swap12 7 8 4 = 4 := rfl
  have h5 : swap12 7 8 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 7 8 i)
  omega

theorem swap_exterior_equations_7_8 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 7 8 C) := by
  refine ⟨swap_matrix_symm 7 8 C hC.1,
          swap_matrix_bound 7 8 C hC.2.1,
          swap_matrix_diag 7 8 C hC.2.2.1,
          swap_matrix_row_sum 7 8 C sum12_swap_7_8 hC.2.2.2.1,
          swap_matrix_balance_7_8 C hC.2.2.2.2.1,
          swap_matrix_target 7 8 C (by decide) sum12_swap_7_8 hC.2.2.2.2.2⟩

theorem sum12_swap_8_9 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 8 9 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_8_9 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 8 9 C i 0 + swap_matrix 8 9 C i 1 + swap_matrix 8 9 C i 2 =
         swap_matrix 8 9 C i 3 + swap_matrix 8 9 C i 4 + swap_matrix 8 9 C i 5 := by
  intro i
  change C (swap12 8 9 i) (swap12 8 9 0) + C (swap12 8 9 i) (swap12 8 9 1) + C (swap12 8 9 i) (swap12 8 9 2) =
         C (swap12 8 9 i) (swap12 8 9 3) + C (swap12 8 9 i) (swap12 8 9 4) + C (swap12 8 9 i) (swap12 8 9 5)
  have h0 : swap12 8 9 0 = 0 := rfl
  have h1 : swap12 8 9 1 = 1 := rfl
  have h2 : swap12 8 9 2 = 2 := rfl
  have h3 : swap12 8 9 3 = 3 := rfl
  have h4 : swap12 8 9 4 = 4 := rfl
  have h5 : swap12 8 9 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 8 9 i)
  omega

theorem swap_exterior_equations_8_9 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 8 9 C) := by
  refine ⟨swap_matrix_symm 8 9 C hC.1,
          swap_matrix_bound 8 9 C hC.2.1,
          swap_matrix_diag 8 9 C hC.2.2.1,
          swap_matrix_row_sum 8 9 C sum12_swap_8_9 hC.2.2.2.1,
          swap_matrix_balance_8_9 C hC.2.2.2.2.1,
          swap_matrix_target 8 9 C (by decide) sum12_swap_8_9 hC.2.2.2.2.2⟩

theorem sum12_swap_9_10 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 9 10 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_9_10 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 9 10 C i 0 + swap_matrix 9 10 C i 1 + swap_matrix 9 10 C i 2 =
         swap_matrix 9 10 C i 3 + swap_matrix 9 10 C i 4 + swap_matrix 9 10 C i 5 := by
  intro i
  change C (swap12 9 10 i) (swap12 9 10 0) + C (swap12 9 10 i) (swap12 9 10 1) + C (swap12 9 10 i) (swap12 9 10 2) =
         C (swap12 9 10 i) (swap12 9 10 3) + C (swap12 9 10 i) (swap12 9 10 4) + C (swap12 9 10 i) (swap12 9 10 5)
  have h0 : swap12 9 10 0 = 0 := rfl
  have h1 : swap12 9 10 1 = 1 := rfl
  have h2 : swap12 9 10 2 = 2 := rfl
  have h3 : swap12 9 10 3 = 3 := rfl
  have h4 : swap12 9 10 4 = 4 := rfl
  have h5 : swap12 9 10 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 9 10 i)
  omega

theorem swap_exterior_equations_9_10 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 9 10 C) := by
  refine ⟨swap_matrix_symm 9 10 C hC.1,
          swap_matrix_bound 9 10 C hC.2.1,
          swap_matrix_diag 9 10 C hC.2.2.1,
          swap_matrix_row_sum 9 10 C sum12_swap_9_10 hC.2.2.2.1,
          swap_matrix_balance_9_10 C hC.2.2.2.2.1,
          swap_matrix_target 9 10 C (by decide) sum12_swap_9_10 hC.2.2.2.2.2⟩

theorem sum12_swap_10_11 (f : Fin 12 → Nat) :
    sum12 (fun j => f (swap12 10 11 j)) = sum12 f := by
  rw [sum12_def, sum12_def]
  dsimp [swap12]
  omega

theorem swap_matrix_balance_10_11 (C : Fin 12 → Fin 12 → Nat)
    (h_bal : ∀ i, C i 0 + C i 1 + C i 2 = C i 3 + C i 4 + C i 5) :
    ∀ i, swap_matrix 10 11 C i 0 + swap_matrix 10 11 C i 1 + swap_matrix 10 11 C i 2 =
         swap_matrix 10 11 C i 3 + swap_matrix 10 11 C i 4 + swap_matrix 10 11 C i 5 := by
  intro i
  change C (swap12 10 11 i) (swap12 10 11 0) + C (swap12 10 11 i) (swap12 10 11 1) + C (swap12 10 11 i) (swap12 10 11 2) =
         C (swap12 10 11 i) (swap12 10 11 3) + C (swap12 10 11 i) (swap12 10 11 4) + C (swap12 10 11 i) (swap12 10 11 5)
  have h0 : swap12 10 11 0 = 0 := rfl
  have h1 : swap12 10 11 1 = 1 := rfl
  have h2 : swap12 10 11 2 = 2 := rfl
  have h3 : swap12 10 11 3 = 3 := rfl
  have h4 : swap12 10 11 4 = 4 := rfl
  have h5 : swap12 10 11 5 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have h := h_bal (swap12 10 11 i)
  omega

theorem swap_exterior_equations_10_11 (C : Fin 12 → Fin 12 → Nat) (hC : ExteriorEquations C) :
    ExteriorEquations (swap_matrix 10 11 C) := by
  refine ⟨swap_matrix_symm 10 11 C hC.1,
          swap_matrix_bound 10 11 C hC.2.1,
          swap_matrix_diag 10 11 C hC.2.2.1,
          swap_matrix_row_sum 10 11 C sum12_swap_10_11 hC.2.2.2.1,
          swap_matrix_balance_10_11 C hC.2.2.2.2.1,
          swap_matrix_target 10 11 C (by decide) sum12_swap_10_11 hC.2.2.2.2.2⟩

end Matrix99

#print axioms Matrix99.swap_exterior_equations_1_2
#print axioms Matrix99.swap_exterior_equations_3_4
#print axioms Matrix99.swap_exterior_equations_4_5
#print axioms Matrix99.swap_exterior_equations_6_7
#print axioms Matrix99.swap_exterior_equations_7_8
#print axioms Matrix99.swap_exterior_equations_8_9
#print axioms Matrix99.swap_exterior_equations_9_10
#print axioms Matrix99.swap_exterior_equations_10_11
