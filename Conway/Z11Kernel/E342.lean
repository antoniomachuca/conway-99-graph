import Conway.Z11Kernel
import Conway.Z11Kernel.L343
import Conway.Z11Kernel.L344
import Conway.Z11Kernel.L345
import Conway.Z11Kernel.E346

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_342 : rowOpen [112014] 6 2643 6 14 [6] = true := by
  decide +kernel

theorem step_342_0 : step 0 [112014] 6 2643 6 14 5 [6] = some (7, 2643, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_342_1 : step 1 [112014] 6 2643 6 14 5 [6] = some (7, 49299, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_342_2 : step 2 [112014] 6 2643 6 14 5 [6] = some (7, 95955, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_342_3 : step 3 [112014] 6 2643 6 14 5 [6] = some (7, 142611, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_342_4 : step 4 [112014] 6 2643 6 14 5 [6] = none := by
  decide +kernel

theorem step_342_5 : step 5 [112014] 6 2643 6 14 5 [6] = none := by
  decide +kernel

theorem shape_342 : search 185 [112014] 6 2643 6 14 5 9 [6] =
    (((((search 184 [112014] 7 2643 6 14 5 9 [6] ++ search 184 [112014] 7 49299 5 13 5 9 [4]) ++ search 184 [112014] 7 95955 4 10 5 9 [2]) ++ search 184 [112014] 7 142611 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_342]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_342_0, step_342_1, step_342_2, step_342_3, step_342_4, step_342_5]

theorem empty_342 : search 185 [112014] 6 2643 6 14 5 9 [6] = [] := by
  rw [shape_342]
  rw [leaf_343, leaf_344, leaf_345, empty_346]
  rfl
