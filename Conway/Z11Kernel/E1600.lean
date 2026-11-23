import Conway.Z11Kernel
import Conway.Z11Kernel.L1601
import Conway.Z11Kernel.E1602

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1600 : rowOpen [] 6 10928 1 1 [] = true := by
  decide +kernel

theorem step_1600_0 : step 0 [] 6 10928 1 1 1 [] = some (7, 10928, 1, 1, 0, []) := by
  decide +kernel

theorem step_1600_1 : step 1 [] 6 10928 1 1 1 [] = some (7, 57584, 0, 0, 1, []) := by
  decide +kernel

theorem step_1600_2 : step 2 [] 6 10928 1 1 1 [] = none := by
  decide +kernel

theorem step_1600_3 : step 3 [] 6 10928 1 1 1 [] = none := by
  decide +kernel

theorem step_1600_4 : step 4 [] 6 10928 1 1 1 [] = none := by
  decide +kernel

theorem step_1600_5 : step 5 [] 6 10928 1 1 1 [] = none := by
  decide +kernel

theorem shape_1600 : search 194 [] 6 10928 1 1 1 9 [] =
    (((((search 193 [] 7 10928 1 1 0 9 [] ++ search 193 [] 7 57584 0 0 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1600]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1600_0, step_1600_1, step_1600_2, step_1600_3, step_1600_4, step_1600_5]

theorem empty_1600 : search 194 [] 6 10928 1 1 1 9 [] = [] := by
  rw [shape_1600]
  rw [leaf_1601, empty_1602]
  rfl
