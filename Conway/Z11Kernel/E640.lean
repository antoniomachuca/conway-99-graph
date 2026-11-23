import Conway.Z11Kernel
import Conway.Z11Kernel.L641
import Conway.Z11Kernel.L642
import Conway.Z11Kernel.L643
import Conway.Z11Kernel.E644
import Conway.Z11Kernel.L650
import Conway.Z11Kernel.L651

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_640 : rowOpen [337734] 3 3 11 25 [19] = true := by
  decide +kernel

theorem step_640_0 : step 0 [337734] 3 3 11 25 5 [19] = some (4, 3, 11, 25, 5, [19]) := by
  decide +kernel

theorem step_640_1 : step 1 [337734] 3 3 11 25 5 [19] = some (4, 219, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_640_2 : step 2 [337734] 3 3 11 25 5 [19] = some (4, 435, 9, 21, 5, [13]) := by
  decide +kernel

theorem step_640_3 : step 3 [337734] 3 3 11 25 5 [19] = some (4, 651, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_640_4 : step 4 [337734] 3 3 11 25 5 [19] = some (4, 867, 7, 9, 5, [7]) := by
  decide +kernel

theorem step_640_5 : step 5 [337734] 3 3 11 25 5 [19] = some (4, 1083, 6, 0, 5, [4]) := by
  decide +kernel

theorem shape_640 : search 188 [337734] 3 3 11 25 5 9 [19] =
    (((((search 187 [337734] 4 3 11 25 5 9 [19] ++ search 187 [337734] 4 219 10 24 5 9 [16]) ++ search 187 [337734] 4 435 9 21 5 9 [13]) ++ search 187 [337734] 4 651 8 16 5 9 [10]) ++ search 187 [337734] 4 867 7 9 5 9 [7]) ++ search 187 [337734] 4 1083 6 0 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_640]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_640_0, step_640_1, step_640_2, step_640_3, step_640_4, step_640_5]

theorem empty_640 : search 188 [337734] 3 3 11 25 5 9 [19] = [] := by
  rw [shape_640]
  rw [leaf_641, leaf_642, leaf_643, empty_644, leaf_650, leaf_651]
  rfl
