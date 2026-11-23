import Conway.Z11Kernel
import Conway.Z11Kernel.E750
import Conway.Z11Kernel.E756
import Conway.Z11Kernel.E765
import Conway.Z11Kernel.L776

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_749 : rowOpen [337734] 3 111 8 16 [10] = true := by
  decide +kernel

theorem step_749_0 : step 0 [337734] 3 111 8 16 5 [10] = some (4, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_749_1 : step 1 [337734] 3 111 8 16 5 [10] = some (4, 327, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_749_2 : step 2 [337734] 3 111 8 16 5 [10] = some (4, 543, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_749_3 : step 3 [337734] 3 111 8 16 5 [10] = some (4, 759, 5, 7, 5, [1]) := by
  decide +kernel

theorem step_749_4 : step 4 [337734] 3 111 8 16 5 [10] = none := by
  decide +kernel

theorem step_749_5 : step 5 [337734] 3 111 8 16 5 [10] = none := by
  decide +kernel

theorem shape_749 : search 188 [337734] 3 111 8 16 5 9 [10] =
    (((((search 187 [337734] 4 111 8 16 5 9 [10] ++ search 187 [337734] 4 327 7 15 5 9 [7]) ++ search 187 [337734] 4 543 6 12 5 9 [4]) ++ search 187 [337734] 4 759 5 7 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_749]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_749_0, step_749_1, step_749_2, step_749_3, step_749_4, step_749_5]

theorem empty_749 : search 188 [337734] 3 111 8 16 5 9 [10] = [] := by
  rw [shape_749]
  rw [empty_750, empty_756, empty_765, leaf_776]
  rfl
