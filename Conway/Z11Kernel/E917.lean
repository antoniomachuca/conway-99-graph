import Conway.Z11Kernel
import Conway.Z11Kernel.L918
import Conway.Z11Kernel.L919
import Conway.Z11Kernel.L920

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_917 : rowOpen [337734, 5600499] 2 9 10 24 [16, 10] = true := by
  decide +kernel

theorem step_917_0 : step 0 [337734, 5600499] 2 9 10 24 5 [16, 10] = some (3, 9, 10, 24, 5, [16, 10]) := by
  decide +kernel

theorem step_917_1 : step 1 [337734, 5600499] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_917_2 : step 2 [337734, 5600499] 2 9 10 24 5 [16, 10] = some (3, 81, 8, 18, 5, [10, 8]) := by
  decide +kernel

theorem step_917_3 : step 3 [337734, 5600499] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_917_4 : step 4 [337734, 5600499] 2 9 10 24 5 [16, 10] = some (3, 153, 6, 4, 5, [4, 6]) := by
  decide +kernel

theorem step_917_5 : step 5 [337734, 5600499] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem shape_917 : search 181 [337734, 5600499] 2 9 10 24 5 9 [16, 10] =
    (((((search 180 [337734, 5600499] 3 9 10 24 5 9 [16, 10] ++ []) ++ search 180 [337734, 5600499] 3 81 8 18 5 9 [10, 8]) ++ []) ++ search 180 [337734, 5600499] 3 153 6 4 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_917]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_917_0, step_917_1, step_917_2, step_917_3, step_917_4, step_917_5]

theorem empty_917 : search 181 [337734, 5600499] 2 9 10 24 5 9 [16, 10] = [] := by
  rw [shape_917]
  rw [leaf_918, leaf_919, leaf_920]
  rfl
