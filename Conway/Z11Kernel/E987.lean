import Conway.Z11Kernel
import Conway.Z11Kernel.L988
import Conway.Z11Kernel.L989
import Conway.Z11Kernel.E990

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_987 : rowOpen [] 5 3120 4 6 [] = true := by
  decide +kernel

theorem step_987_0 : step 0 [] 5 3120 4 6 2 [] = some (6, 3120, 4, 6, 0, []) := by
  decide +kernel

theorem step_987_1 : step 1 [] 5 3120 4 6 2 [] = some (6, 10896, 3, 5, 1, []) := by
  decide +kernel

theorem step_987_2 : step 2 [] 5 3120 4 6 2 [] = some (6, 18672, 2, 2, 2, []) := by
  decide +kernel

theorem step_987_3 : step 3 [] 5 3120 4 6 2 [] = none := by
  decide +kernel

theorem step_987_4 : step 4 [] 5 3120 4 6 2 [] = none := by
  decide +kernel

theorem step_987_5 : step 5 [] 5 3120 4 6 2 [] = none := by
  decide +kernel

theorem shape_987 : search 195 [] 5 3120 4 6 2 9 [] =
    (((((search 194 [] 6 3120 4 6 0 9 [] ++ search 194 [] 6 10896 3 5 1 9 []) ++ search 194 [] 6 18672 2 2 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_987]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_987_0, step_987_1, step_987_2, step_987_3, step_987_4, step_987_5]

theorem empty_987 : search 195 [] 5 3120 4 6 2 9 [] = [] := by
  rw [shape_987]
  rw [leaf_988, leaf_989, empty_990]
  rfl
