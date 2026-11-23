import Conway.Z11Kernel
import Conway.Z11Kernel.L59
import Conway.Z11Kernel.L60
import Conway.Z11Kernel.E61

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_58 : rowOpen [112014] 6 32655 4 6 [4] = true := by
  decide +kernel

theorem step_58_0 : step 0 [112014] 6 32655 4 6 5 [4] = some (7, 32655, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_58_1 : step 1 [112014] 6 32655 4 6 5 [4] = some (7, 79311, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_58_2 : step 2 [112014] 6 32655 4 6 5 [4] = some (7, 125967, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_58_3 : step 3 [112014] 6 32655 4 6 5 [4] = none := by
  decide +kernel

theorem step_58_4 : step 4 [112014] 6 32655 4 6 5 [4] = none := by
  decide +kernel

theorem step_58_5 : step 5 [112014] 6 32655 4 6 5 [4] = none := by
  decide +kernel

theorem shape_58 : search 185 [112014] 6 32655 4 6 5 9 [4] =
    (((((search 184 [112014] 7 32655 4 6 5 9 [4] ++ search 184 [112014] 7 79311 3 5 5 9 [2]) ++ search 184 [112014] 7 125967 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_58]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_58_0, step_58_1, step_58_2, step_58_3, step_58_4, step_58_5]

theorem empty_58 : search 185 [112014] 6 32655 4 6 5 9 [4] = [] := by
  rw [shape_58]
  rw [leaf_59, leaf_60, empty_61]
  rfl
