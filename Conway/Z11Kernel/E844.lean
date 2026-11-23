import Conway.Z11Kernel
import Conway.Z11Kernel.L845
import Conway.Z11Kernel.L846
import Conway.Z11Kernel.E847
import Conway.Z11Kernel.E860
import Conway.Z11Kernel.L868

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_844 : rowOpen [337734] 4 51 8 18 [10] = true := by
  decide +kernel

theorem step_844_0 : step 0 [337734] 4 51 8 18 5 [10] = some (5, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_844_1 : step 1 [337734] 4 51 8 18 5 [10] = some (5, 1347, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_844_2 : step 2 [337734] 4 51 8 18 5 [10] = some (5, 2643, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_844_3 : step 3 [337734] 4 51 8 18 5 [10] = some (5, 3939, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_844_4 : step 4 [337734] 4 51 8 18 5 [10] = some (5, 5235, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_844_5 : step 5 [337734] 4 51 8 18 5 [10] = none := by
  decide +kernel

theorem shape_844 : search 187 [337734] 4 51 8 18 5 9 [10] =
    (((((search 186 [337734] 5 51 8 18 5 9 [10] ++ search 186 [337734] 5 1347 7 17 5 9 [8]) ++ search 186 [337734] 5 2643 6 14 5 9 [6]) ++ search 186 [337734] 5 3939 5 9 5 9 [4]) ++ search 186 [337734] 5 5235 4 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_844]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_844_0, step_844_1, step_844_2, step_844_3, step_844_4, step_844_5]

theorem empty_844 : search 187 [337734] 4 51 8 18 5 9 [10] = [] := by
  rw [shape_844]
  rw [leaf_845, leaf_846, empty_847, empty_860, leaf_868]
  rfl
