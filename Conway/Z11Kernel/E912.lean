import Conway.Z11Kernel
import Conway.Z11Kernel.L913
import Conway.Z11Kernel.L914
import Conway.Z11Kernel.L915
import Conway.Z11Kernel.E916

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_912 : rowOpen [337734] 8 561651 3 9 [0] = true := by
  decide +kernel

theorem step_912_0 : step 0 [337734] 8 561651 3 9 5 [0] = some (9, 561651, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_912_1 : step 1 [337734] 8 561651 3 9 5 [0] = some (9, 2241267, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_912_2 : step 2 [337734] 8 561651 3 9 5 [0] = some (9, 3920883, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_912_3 : step 3 [337734] 8 561651 3 9 5 [0] = some (9, 5600499, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_912_4 : step 4 [337734] 8 561651 3 9 5 [0] = none := by
  decide +kernel

theorem step_912_5 : step 5 [337734] 8 561651 3 9 5 [0] = none := by
  decide +kernel

theorem shape_912 : search 183 [337734] 8 561651 3 9 5 9 [0] =
    (((((search 182 [337734] 9 561651 3 9 5 9 [0] ++ search 182 [337734] 9 2241267 2 8 5 9 [0]) ++ search 182 [337734] 9 3920883 1 5 5 9 [0]) ++ search 182 [337734] 9 5600499 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_912]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_912_0, step_912_1, step_912_2, step_912_3, step_912_4, step_912_5]

theorem empty_912 : search 183 [337734] 8 561651 3 9 5 9 [0] = [] := by
  rw [shape_912]
  rw [leaf_913, leaf_914, leaf_915, empty_916]
  rfl
