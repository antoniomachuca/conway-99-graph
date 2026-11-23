import Conway.Z11Kernel
import Conway.Z11Kernel.L653
import Conway.Z11Kernel.L654
import Conway.Z11Kernel.E655
import Conway.Z11Kernel.E675
import Conway.Z11Kernel.L695

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_652 : rowOpen [337734] 3 39 10 24 [16] = true := by
  decide +kernel

theorem step_652_0 : step 0 [337734] 3 39 10 24 5 [16] = some (4, 39, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_652_1 : step 1 [337734] 3 39 10 24 5 [16] = some (4, 255, 9, 23, 5, [13]) := by
  decide +kernel

theorem step_652_2 : step 2 [337734] 3 39 10 24 5 [16] = some (4, 471, 8, 20, 5, [10]) := by
  decide +kernel

theorem step_652_3 : step 3 [337734] 3 39 10 24 5 [16] = some (4, 687, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_652_4 : step 4 [337734] 3 39 10 24 5 [16] = some (4, 903, 6, 8, 5, [4]) := by
  decide +kernel

theorem step_652_5 : step 5 [337734] 3 39 10 24 5 [16] = none := by
  decide +kernel

theorem shape_652 : search 188 [337734] 3 39 10 24 5 9 [16] =
    (((((search 187 [337734] 4 39 10 24 5 9 [16] ++ search 187 [337734] 4 255 9 23 5 9 [13]) ++ search 187 [337734] 4 471 8 20 5 9 [10]) ++ search 187 [337734] 4 687 7 15 5 9 [7]) ++ search 187 [337734] 4 903 6 8 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_652]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_652_0, step_652_1, step_652_2, step_652_3, step_652_4, step_652_5]

theorem empty_652 : search 188 [337734] 3 39 10 24 5 9 [16] = [] := by
  rw [shape_652]
  rw [leaf_653, leaf_654, empty_655, empty_675, leaf_695]
  rfl
