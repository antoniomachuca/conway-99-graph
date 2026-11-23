import Conway.Z11Kernel
import Conway.Z11Kernel.L936
import Conway.Z11Kernel.L937
import Conway.Z11Kernel.L938
import Conway.Z11Kernel.E939

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_935 : rowOpen [337734] 8 17331 3 9 [0] = true := by
  decide +kernel

theorem step_935_0 : step 0 [337734] 8 17331 3 9 5 [0] = some (9, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_935_1 : step 1 [337734] 8 17331 3 9 5 [0] = some (9, 1696947, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_935_2 : step 2 [337734] 8 17331 3 9 5 [0] = some (9, 3376563, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_935_3 : step 3 [337734] 8 17331 3 9 5 [0] = some (9, 5056179, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_935_4 : step 4 [337734] 8 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_935_5 : step 5 [337734] 8 17331 3 9 5 [0] = none := by
  decide +kernel

theorem shape_935 : search 183 [337734] 8 17331 3 9 5 9 [0] =
    (((((search 182 [337734] 9 17331 3 9 5 9 [0] ++ search 182 [337734] 9 1696947 2 8 5 9 [0]) ++ search 182 [337734] 9 3376563 1 5 5 9 [0]) ++ search 182 [337734] 9 5056179 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_935]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_935_0, step_935_1, step_935_2, step_935_3, step_935_4, step_935_5]

theorem empty_935 : search 183 [337734] 8 17331 3 9 5 9 [0] = [] := by
  rw [shape_935]
  rw [leaf_936, leaf_937, leaf_938, empty_939]
  rfl
