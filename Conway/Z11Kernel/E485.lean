import Conway.Z11Kernel
import Conway.Z11Kernel.L486
import Conway.Z11Kernel.L487
import Conway.Z11Kernel.L488
import Conway.Z11Kernel.E489

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_485 : rowOpen [112014] 6 483 6 14 [6] = true := by
  decide +kernel

theorem step_485_0 : step 0 [112014] 6 483 6 14 5 [6] = some (7, 483, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_485_1 : step 1 [112014] 6 483 6 14 5 [6] = some (7, 47139, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_485_2 : step 2 [112014] 6 483 6 14 5 [6] = some (7, 93795, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_485_3 : step 3 [112014] 6 483 6 14 5 [6] = some (7, 140451, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_485_4 : step 4 [112014] 6 483 6 14 5 [6] = none := by
  decide +kernel

theorem step_485_5 : step 5 [112014] 6 483 6 14 5 [6] = none := by
  decide +kernel

theorem shape_485 : search 185 [112014] 6 483 6 14 5 9 [6] =
    (((((search 184 [112014] 7 483 6 14 5 9 [6] ++ search 184 [112014] 7 47139 5 13 5 9 [4]) ++ search 184 [112014] 7 93795 4 10 5 9 [2]) ++ search 184 [112014] 7 140451 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_485]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_485_0, step_485_1, step_485_2, step_485_3, step_485_4, step_485_5]

theorem empty_485 : search 185 [112014] 6 483 6 14 5 9 [6] = [] := by
  rw [shape_485]
  rw [leaf_486, leaf_487, leaf_488, empty_489]
  rfl
