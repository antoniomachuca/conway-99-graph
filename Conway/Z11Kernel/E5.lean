import Conway.Z11Kernel
import Conway.Z11Kernel.L6
import Conway.Z11Kernel.L7
import Conway.Z11Kernel.L8
import Conway.Z11Kernel.E9

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5 : rowOpen [] 2 18 11 25 [] = true := by
  decide +kernel

theorem step_5_0 : step 0 [] 2 18 11 25 3 [] = some (3, 18, 11, 25, 0, []) := by
  decide +kernel

theorem step_5_1 : step 1 [] 2 18 11 25 3 [] = some (3, 54, 10, 24, 1, []) := by
  decide +kernel

theorem step_5_2 : step 2 [] 2 18 11 25 3 [] = some (3, 90, 9, 21, 2, []) := by
  decide +kernel

theorem step_5_3 : step 3 [] 2 18 11 25 3 [] = some (3, 126, 8, 16, 3, []) := by
  decide +kernel

theorem step_5_4 : step 4 [] 2 18 11 25 3 [] = none := by
  decide +kernel

theorem step_5_5 : step 5 [] 2 18 11 25 3 [] = none := by
  decide +kernel

theorem shape_5 : search 198 [] 2 18 11 25 3 9 [] =
    (((((search 197 [] 3 18 11 25 0 9 [] ++ search 197 [] 3 54 10 24 1 9 []) ++ search 197 [] 3 90 9 21 2 9 []) ++ search 197 [] 3 126 8 16 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5_0, step_5_1, step_5_2, step_5_3, step_5_4, step_5_5]

theorem empty_5 : search 198 [] 2 18 11 25 3 9 [] = [] := by
  rw [shape_5]
  rw [leaf_6, leaf_7, leaf_8, empty_9]
  rfl
