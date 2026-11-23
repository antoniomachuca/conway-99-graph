import Conway.Z11Kernel
import Conway.Z11Kernel.E530
import Conway.Z11Kernel.L546
import Conway.Z11Kernel.E547

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_529 : rowOpen [112014] 5 1779 5 13 [4] = true := by
  decide +kernel

theorem step_529_0 : step 0 [112014] 5 1779 5 13 5 [4] = some (6, 1779, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_529_1 : step 1 [112014] 5 1779 5 13 5 [4] = some (6, 9555, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_529_2 : step 2 [112014] 5 1779 5 13 5 [4] = some (6, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_529_3 : step 3 [112014] 5 1779 5 13 5 [4] = none := by
  decide +kernel

theorem step_529_4 : step 4 [112014] 5 1779 5 13 5 [4] = none := by
  decide +kernel

theorem step_529_5 : step 5 [112014] 5 1779 5 13 5 [4] = none := by
  decide +kernel

theorem shape_529 : search 186 [112014] 5 1779 5 13 5 9 [4] =
    (((((search 185 [112014] 6 1779 5 13 5 9 [4] ++ search 185 [112014] 6 9555 4 12 5 9 [2]) ++ search 185 [112014] 6 17331 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_529]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_529_0, step_529_1, step_529_2, step_529_3, step_529_4, step_529_5]

theorem empty_529 : search 186 [112014] 5 1779 5 13 5 9 [4] = [] := by
  rw [shape_529]
  rw [empty_530, leaf_546, empty_547]
  rfl
