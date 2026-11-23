import Conway.Z11Kernel
import Conway.Z11Kernel.L71
import Conway.Z11Kernel.E72
import Conway.Z11Kernel.L86
import Conway.Z11Kernel.L87
import Conway.Z11Kernel.E88

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_70 : rowOpen [112014] 5 2847 7 19 [10] = true := by
  decide +kernel

theorem step_70_0 : step 0 [112014] 5 2847 7 19 5 [10] = some (6, 2847, 7, 19, 5, [10]) := by
  decide +kernel

theorem step_70_1 : step 1 [112014] 5 2847 7 19 5 [10] = some (6, 10623, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_70_2 : step 2 [112014] 5 2847 7 19 5 [10] = some (6, 18399, 5, 15, 5, [6]) := by
  decide +kernel

theorem step_70_3 : step 3 [112014] 5 2847 7 19 5 [10] = some (6, 26175, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_70_4 : step 4 [112014] 5 2847 7 19 5 [10] = some (6, 33951, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_70_5 : step 5 [112014] 5 2847 7 19 5 [10] = none := by
  decide +kernel

theorem shape_70 : search 186 [112014] 5 2847 7 19 5 9 [10] =
    (((((search 185 [112014] 6 2847 7 19 5 9 [10] ++ search 185 [112014] 6 10623 6 18 5 9 [8]) ++ search 185 [112014] 6 18399 5 15 5 9 [6]) ++ search 185 [112014] 6 26175 4 10 5 9 [4]) ++ search 185 [112014] 6 33951 3 3 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_70]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_70_0, step_70_1, step_70_2, step_70_3, step_70_4, step_70_5]

theorem empty_70 : search 186 [112014] 5 2847 7 19 5 9 [10] = [] := by
  rw [shape_70]
  rw [leaf_71, empty_72, leaf_86, leaf_87, empty_88]
  rfl
