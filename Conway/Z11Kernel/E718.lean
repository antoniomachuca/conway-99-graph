import Conway.Z11Kernel
import Conway.Z11Kernel.E719
import Conway.Z11Kernel.L725
import Conway.Z11Kernel.E726
import Conway.Z11Kernel.L731

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_718 : rowOpen [337734] 4 507 7 17 [7] = true := by
  decide +kernel

theorem step_718_0 : step 0 [337734] 4 507 7 17 5 [7] = some (5, 507, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_718_1 : step 1 [337734] 4 507 7 17 5 [7] = some (5, 1803, 6, 16, 5, [5]) := by
  decide +kernel

theorem step_718_2 : step 2 [337734] 4 507 7 17 5 [7] = some (5, 3099, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_718_3 : step 3 [337734] 4 507 7 17 5 [7] = some (5, 4395, 4, 8, 5, [1]) := by
  decide +kernel

theorem step_718_4 : step 4 [337734] 4 507 7 17 5 [7] = none := by
  decide +kernel

theorem step_718_5 : step 5 [337734] 4 507 7 17 5 [7] = none := by
  decide +kernel

theorem shape_718 : search 187 [337734] 4 507 7 17 5 9 [7] =
    (((((search 186 [337734] 5 507 7 17 5 9 [7] ++ search 186 [337734] 5 1803 6 16 5 9 [5]) ++ search 186 [337734] 5 3099 5 13 5 9 [3]) ++ search 186 [337734] 5 4395 4 8 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_718]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_718_0, step_718_1, step_718_2, step_718_3, step_718_4, step_718_5]

theorem empty_718 : search 187 [337734] 4 507 7 17 5 9 [7] = [] := by
  rw [shape_718]
  rw [empty_719, leaf_725, empty_726, leaf_731]
  rfl
