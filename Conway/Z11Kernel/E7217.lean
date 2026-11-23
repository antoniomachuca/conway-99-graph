import Conway.Z11Kernel
import Conway.Z11Kernel.L7218
import Conway.Z11Kernel.L7219
import Conway.Z11Kernel.L7220
import Conway.Z11Kernel.L7221
import Conway.Z11Kernel.L7222

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7217 : rowOpen [2015584, 5935034, 2126954] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7217_0 : step 0 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7217_1 : step 1 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_7217_2 : step 2 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 15, 13]) := by
  decide +kernel

theorem step_7217_3 : step 3 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 14, 10]) := by
  decide +kernel

theorem step_7217_4 : step 4 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 13, 7]) := by
  decide +kernel

theorem step_7217_5 : step 5 [2015584, 5935034, 2126954] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7217 : search 172 [2015584, 5935034, 2126954] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 5935034, 2126954] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 5935034, 2126954] 5 1351 8 22 5 9 [8, 16, 16]) ++ search 171 [2015584, 5935034, 2126954] 5 2647 7 19 5 9 [7, 15, 13]) ++ search 171 [2015584, 5935034, 2126954] 5 3943 6 14 5 9 [6, 14, 10]) ++ search 171 [2015584, 5935034, 2126954] 5 5239 5 7 5 9 [5, 13, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7217]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7217_0, step_7217_1, step_7217_2, step_7217_3, step_7217_4, step_7217_5]

theorem empty_7217 : search 172 [2015584, 5935034, 2126954] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7217]
  rw [leaf_7218, leaf_7219, leaf_7220, leaf_7221, leaf_7222]
  rfl
