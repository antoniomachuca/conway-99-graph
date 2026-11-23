import Conway.Z11Kernel
import Conway.Z11Kernel.L5878
import Conway.Z11Kernel.L5879
import Conway.Z11Kernel.E5880
import Conway.Z11Kernel.L5892

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5877 : rowOpen [2015584, 959474] 6 10802 7 21 [7, 7] = true := by
  decide +kernel

theorem step_5877_0 : step 0 [2015584, 959474] 6 10802 7 21 5 [7, 7] = some (7, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5877_1 : step 1 [2015584, 959474] 6 10802 7 21 5 [7, 7] = some (7, 57458, 6, 20, 5, [6, 5]) := by
  decide +kernel

theorem step_5877_2 : step 2 [2015584, 959474] 6 10802 7 21 5 [7, 7] = some (7, 104114, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5877_3 : step 3 [2015584, 959474] 6 10802 7 21 5 [7, 7] = some (7, 150770, 4, 12, 5, [4, 1]) := by
  decide +kernel

theorem step_5877_4 : step 4 [2015584, 959474] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_5877_5 : step 5 [2015584, 959474] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_5877 : search 177 [2015584, 959474] 6 10802 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 959474] 7 10802 7 21 5 9 [7, 7] ++ search 176 [2015584, 959474] 7 57458 6 20 5 9 [6, 5]) ++ search 176 [2015584, 959474] 7 104114 5 17 5 9 [5, 3]) ++ search 176 [2015584, 959474] 7 150770 4 12 5 9 [4, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5877]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5877_0, step_5877_1, step_5877_2, step_5877_3, step_5877_4, step_5877_5]

theorem empty_5877 : search 177 [2015584, 959474] 6 10802 7 21 5 9 [7, 7] = [] := by
  rw [shape_5877]
  rw [leaf_5878, leaf_5879, empty_5880, leaf_5892]
  rfl
