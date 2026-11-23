import Conway.Z11Kernel
import Conway.Z11Kernel.L580
import Conway.Z11Kernel.L581
import Conway.Z11Kernel.L582
import Conway.Z11Kernel.E583

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_579 : rowOpen [112014] 8 10851 3 9 [0] = true := by
  decide +kernel

theorem step_579_0 : step 0 [112014] 8 10851 3 9 5 [0] = some (9, 10851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_579_1 : step 1 [112014] 8 10851 3 9 5 [0] = some (9, 1690467, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_579_2 : step 2 [112014] 8 10851 3 9 5 [0] = some (9, 3370083, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_579_3 : step 3 [112014] 8 10851 3 9 5 [0] = some (9, 5049699, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_579_4 : step 4 [112014] 8 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_579_5 : step 5 [112014] 8 10851 3 9 5 [0] = none := by
  decide +kernel

theorem shape_579 : search 183 [112014] 8 10851 3 9 5 9 [0] =
    (((((search 182 [112014] 9 10851 3 9 5 9 [0] ++ search 182 [112014] 9 1690467 2 8 5 9 [0]) ++ search 182 [112014] 9 3370083 1 5 5 9 [0]) ++ search 182 [112014] 9 5049699 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_579]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_579_0, step_579_1, step_579_2, step_579_3, step_579_4, step_579_5]

theorem empty_579 : search 183 [112014] 8 10851 3 9 5 9 [0] = [] := by
  rw [shape_579]
  rw [leaf_580, leaf_581, leaf_582, empty_583]
  rfl
