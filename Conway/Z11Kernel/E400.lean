import Conway.Z11Kernel
import Conway.Z11Kernel.L401
import Conway.Z11Kernel.L402
import Conway.Z11Kernel.L403

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_400 : rowOpen [112014] 7 97251 3 5 [0] = true := by
  decide +kernel

theorem step_400_0 : step 0 [112014] 7 97251 3 5 5 [0] = some (8, 97251, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_400_1 : step 1 [112014] 7 97251 3 5 5 [0] = some (8, 377187, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_400_2 : step 2 [112014] 7 97251 3 5 5 [0] = some (8, 657123, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_400_3 : step 3 [112014] 7 97251 3 5 5 [0] = none := by
  decide +kernel

theorem step_400_4 : step 4 [112014] 7 97251 3 5 5 [0] = none := by
  decide +kernel

theorem step_400_5 : step 5 [112014] 7 97251 3 5 5 [0] = none := by
  decide +kernel

theorem shape_400 : search 184 [112014] 7 97251 3 5 5 9 [0] =
    (((((search 183 [112014] 8 97251 3 5 5 9 [0] ++ search 183 [112014] 8 377187 2 4 5 9 [0]) ++ search 183 [112014] 8 657123 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_400]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_400_0, step_400_1, step_400_2, step_400_3, step_400_4, step_400_5]

theorem empty_400 : search 184 [112014] 7 97251 3 5 5 9 [0] = [] := by
  rw [shape_400]
  rw [leaf_401, leaf_402, leaf_403]
  rfl
