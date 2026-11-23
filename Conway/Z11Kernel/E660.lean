import Conway.Z11Kernel
import Conway.Z11Kernel.L661
import Conway.Z11Kernel.L662
import Conway.Z11Kernel.L663
import Conway.Z11Kernel.L664

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_660 : rowOpen [337734] 6 4359 5 11 [4] = true := by
  decide +kernel

theorem step_660_0 : step 0 [337734] 6 4359 5 11 5 [4] = some (7, 4359, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_660_1 : step 1 [337734] 6 4359 5 11 5 [4] = some (7, 51015, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_660_2 : step 2 [337734] 6 4359 5 11 5 [4] = some (7, 97671, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_660_3 : step 3 [337734] 6 4359 5 11 5 [4] = some (7, 144327, 2, 2, 5, [1]) := by
  decide +kernel

theorem step_660_4 : step 4 [337734] 6 4359 5 11 5 [4] = none := by
  decide +kernel

theorem step_660_5 : step 5 [337734] 6 4359 5 11 5 [4] = none := by
  decide +kernel

theorem shape_660 : search 185 [337734] 6 4359 5 11 5 9 [4] =
    (((((search 184 [337734] 7 4359 5 11 5 9 [4] ++ search 184 [337734] 7 51015 4 10 5 9 [3]) ++ search 184 [337734] 7 97671 3 7 5 9 [2]) ++ search 184 [337734] 7 144327 2 2 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_660]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_660_0, step_660_1, step_660_2, step_660_3, step_660_4, step_660_5]

theorem empty_660 : search 185 [337734] 6 4359 5 11 5 9 [4] = [] := by
  rw [shape_660]
  rw [leaf_661, leaf_662, leaf_663, leaf_664]
  rfl
