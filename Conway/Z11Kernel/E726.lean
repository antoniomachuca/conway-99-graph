import Conway.Z11Kernel
import Conway.Z11Kernel.L727
import Conway.Z11Kernel.L728
import Conway.Z11Kernel.L729
import Conway.Z11Kernel.L730

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_726 : rowOpen [337734] 5 3099 5 13 [3] = true := by
  decide +kernel

theorem step_726_0 : step 0 [337734] 5 3099 5 13 5 [3] = some (6, 3099, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_726_1 : step 1 [337734] 5 3099 5 13 5 [3] = some (6, 10875, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_726_2 : step 2 [337734] 5 3099 5 13 5 [3] = some (6, 18651, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_726_3 : step 3 [337734] 5 3099 5 13 5 [3] = some (6, 26427, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_726_4 : step 4 [337734] 5 3099 5 13 5 [3] = none := by
  decide +kernel

theorem step_726_5 : step 5 [337734] 5 3099 5 13 5 [3] = none := by
  decide +kernel

theorem shape_726 : search 186 [337734] 5 3099 5 13 5 9 [3] =
    (((((search 185 [337734] 6 3099 5 13 5 9 [3] ++ search 185 [337734] 6 10875 4 12 5 9 [2]) ++ search 185 [337734] 6 18651 3 9 5 9 [1]) ++ search 185 [337734] 6 26427 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_726]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_726_0, step_726_1, step_726_2, step_726_3, step_726_4, step_726_5]

theorem empty_726 : search 186 [337734] 5 3099 5 13 5 9 [3] = [] := by
  rw [shape_726]
  rw [leaf_727, leaf_728, leaf_729, leaf_730]
  rfl
