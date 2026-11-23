import Conway.Z11Kernel
import Conway.Z11Kernel.L793
import Conway.Z11Kernel.L794
import Conway.Z11Kernel.L795
import Conway.Z11Kernel.L796

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_792 : rowOpen [337734] 6 18375 4 10 [4] = true := by
  decide +kernel

theorem step_792_0 : step 0 [337734] 6 18375 4 10 5 [4] = some (7, 18375, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_792_1 : step 1 [337734] 6 18375 4 10 5 [4] = some (7, 65031, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_792_2 : step 2 [337734] 6 18375 4 10 5 [4] = some (7, 111687, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_792_3 : step 3 [337734] 6 18375 4 10 5 [4] = some (7, 158343, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_792_4 : step 4 [337734] 6 18375 4 10 5 [4] = none := by
  decide +kernel

theorem step_792_5 : step 5 [337734] 6 18375 4 10 5 [4] = none := by
  decide +kernel

theorem shape_792 : search 185 [337734] 6 18375 4 10 5 9 [4] =
    (((((search 184 [337734] 7 18375 4 10 5 9 [4] ++ search 184 [337734] 7 65031 3 9 5 9 [3]) ++ search 184 [337734] 7 111687 2 6 5 9 [2]) ++ search 184 [337734] 7 158343 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_792]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_792_0, step_792_1, step_792_2, step_792_3, step_792_4, step_792_5]

theorem empty_792 : search 185 [337734] 6 18375 4 10 5 9 [4] = [] := by
  rw [shape_792]
  rw [leaf_793, leaf_794, leaf_795, leaf_796]
  rfl
