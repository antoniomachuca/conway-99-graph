import Conway.Z11Kernel
import Conway.Z11Kernel.L1878
import Conway.Z11Kernel.L1879
import Conway.Z11Kernel.L1880
import Conway.Z11Kernel.L1881

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1877 : rowOpen [57584, 4060599] 3 75 9 19 [7, 13] = true := by
  decide +kernel

theorem step_1877_0 : step 0 [57584, 4060599] 3 75 9 19 5 [7, 13] = some (4, 75, 9, 19, 5, [7, 13]) := by
  decide +kernel

theorem step_1877_1 : step 1 [57584, 4060599] 3 75 9 19 5 [7, 13] = some (4, 291, 8, 18, 5, [5, 12]) := by
  decide +kernel

theorem step_1877_2 : step 2 [57584, 4060599] 3 75 9 19 5 [7, 13] = some (4, 507, 7, 15, 5, [3, 11]) := by
  decide +kernel

theorem step_1877_3 : step 3 [57584, 4060599] 3 75 9 19 5 [7, 13] = some (4, 723, 6, 10, 5, [1, 10]) := by
  decide +kernel

theorem step_1877_4 : step 4 [57584, 4060599] 3 75 9 19 5 [7, 13] = none := by
  decide +kernel

theorem step_1877_5 : step 5 [57584, 4060599] 3 75 9 19 5 [7, 13] = none := by
  decide +kernel

theorem shape_1877 : search 180 [57584, 4060599] 3 75 9 19 5 9 [7, 13] =
    (((((search 179 [57584, 4060599] 4 75 9 19 5 9 [7, 13] ++ search 179 [57584, 4060599] 4 291 8 18 5 9 [5, 12]) ++ search 179 [57584, 4060599] 4 507 7 15 5 9 [3, 11]) ++ search 179 [57584, 4060599] 4 723 6 10 5 9 [1, 10]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1877]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1877_0, step_1877_1, step_1877_2, step_1877_3, step_1877_4, step_1877_5]

theorem empty_1877 : search 180 [57584, 4060599] 3 75 9 19 5 9 [7, 13] = [] := by
  rw [shape_1877]
  rw [leaf_1878, leaf_1879, leaf_1880, leaf_1881]
  rfl
