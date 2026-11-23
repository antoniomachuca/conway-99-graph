import Conway.Z11Kernel
import Conway.Z11Kernel.L1004
import Conway.Z11Kernel.L1005
import Conway.Z11Kernel.E1006
import Conway.Z11Kernel.L1057

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1003 : rowOpen [345264] 4 508 6 10 [10] = true := by
  decide +kernel

theorem step_1003_0 : step 0 [345264] 4 508 6 10 5 [10] = some (5, 508, 6, 10, 5, [10]) := by
  decide +kernel

theorem step_1003_1 : step 1 [345264] 4 508 6 10 5 [10] = some (5, 1804, 5, 9, 5, [8]) := by
  decide +kernel

theorem step_1003_2 : step 2 [345264] 4 508 6 10 5 [10] = some (5, 3100, 4, 6, 5, [6]) := by
  decide +kernel

theorem step_1003_3 : step 3 [345264] 4 508 6 10 5 [10] = some (5, 4396, 3, 1, 5, [4]) := by
  decide +kernel

theorem step_1003_4 : step 4 [345264] 4 508 6 10 5 [10] = none := by
  decide +kernel

theorem step_1003_5 : step 5 [345264] 4 508 6 10 5 [10] = none := by
  decide +kernel

theorem shape_1003 : search 187 [345264] 4 508 6 10 5 9 [10] =
    (((((search 186 [345264] 5 508 6 10 5 9 [10] ++ search 186 [345264] 5 1804 5 9 5 9 [8]) ++ search 186 [345264] 5 3100 4 6 5 9 [6]) ++ search 186 [345264] 5 4396 3 1 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1003]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1003_0, step_1003_1, step_1003_2, step_1003_3, step_1003_4, step_1003_5]

theorem empty_1003 : search 187 [345264] 4 508 6 10 5 9 [10] = [] := by
  rw [shape_1003]
  rw [leaf_1004, leaf_1005, empty_1006, leaf_1057]
  rfl
