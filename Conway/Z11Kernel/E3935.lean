import Conway.Z11Kernel
import Conway.Z11Kernel.L3936
import Conway.Z11Kernel.L3937
import Conway.Z11Kernel.L3938
import Conway.Z11Kernel.E3939

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3935 : rowOpen [2015584, 2126954] 8 896186 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3935_0 : step 0 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = some (9, 896186, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3935_1 : step 1 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = some (9, 2575802, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3935_2 : step 2 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = some (9, 4255418, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3935_3 : step 3 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = some (9, 5935034, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3935_4 : step 4 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3935_5 : step 5 [2015584, 2126954] 8 896186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3935 : search 175 [2015584, 2126954] 8 896186 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2126954] 9 896186 3 9 5 9 [3, 3] ++ search 174 [2015584, 2126954] 9 2575802 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2126954] 9 4255418 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2126954] 9 5935034 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3935]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3935_0, step_3935_1, step_3935_2, step_3935_3, step_3935_4, step_3935_5]

theorem empty_3935 : search 175 [2015584, 2126954] 8 896186 3 9 5 9 [3, 3] = [] := by
  rw [shape_3935]
  rw [leaf_3936, leaf_3937, leaf_3938, empty_3939]
  rfl
