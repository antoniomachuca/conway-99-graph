import Conway.Z11Kernel
import Conway.Z11Kernel.L874
import Conway.Z11Kernel.L875
import Conway.Z11Kernel.L876
import Conway.Z11Kernel.L877

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_873 : rowOpen [337734] 6 15819 5 13 [5] = true := by
  decide +kernel

theorem step_873_0 : step 0 [337734] 6 15819 5 13 5 [5] = some (7, 15819, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_873_1 : step 1 [337734] 6 15819 5 13 5 [5] = some (7, 62475, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_873_2 : step 2 [337734] 6 15819 5 13 5 [5] = some (7, 109131, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_873_3 : step 3 [337734] 6 15819 5 13 5 [5] = some (7, 155787, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_873_4 : step 4 [337734] 6 15819 5 13 5 [5] = none := by
  decide +kernel

theorem step_873_5 : step 5 [337734] 6 15819 5 13 5 [5] = none := by
  decide +kernel

theorem shape_873 : search 185 [337734] 6 15819 5 13 5 9 [5] =
    (((((search 184 [337734] 7 15819 5 13 5 9 [5] ++ search 184 [337734] 7 62475 4 12 5 9 [4]) ++ search 184 [337734] 7 109131 3 9 5 9 [3]) ++ search 184 [337734] 7 155787 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_873]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_873_0, step_873_1, step_873_2, step_873_3, step_873_4, step_873_5]

theorem empty_873 : search 185 [337734] 6 15819 5 13 5 9 [5] = [] := by
  rw [shape_873]
  rw [leaf_874, leaf_875, leaf_876, leaf_877]
  rfl
