import Conway.Z11Kernel
import Conway.Z11Kernel.L798
import Conway.Z11Kernel.L799
import Conway.Z11Kernel.L800

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_797 : rowOpen [337734] 6 26151 3 5 [3] = true := by
  decide +kernel

theorem step_797_0 : step 0 [337734] 6 26151 3 5 5 [3] = some (7, 26151, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_797_1 : step 1 [337734] 6 26151 3 5 5 [3] = some (7, 72807, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_797_2 : step 2 [337734] 6 26151 3 5 5 [3] = some (7, 119463, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_797_3 : step 3 [337734] 6 26151 3 5 5 [3] = none := by
  decide +kernel

theorem step_797_4 : step 4 [337734] 6 26151 3 5 5 [3] = none := by
  decide +kernel

theorem step_797_5 : step 5 [337734] 6 26151 3 5 5 [3] = none := by
  decide +kernel

theorem shape_797 : search 185 [337734] 6 26151 3 5 5 9 [3] =
    (((((search 184 [337734] 7 26151 3 5 5 9 [3] ++ search 184 [337734] 7 72807 2 4 5 9 [2]) ++ search 184 [337734] 7 119463 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_797]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_797_0, step_797_1, step_797_2, step_797_3, step_797_4, step_797_5]

theorem empty_797 : search 185 [337734] 6 26151 3 5 5 9 [3] = [] := by
  rw [shape_797]
  rw [leaf_798, leaf_799, leaf_800]
  rfl
