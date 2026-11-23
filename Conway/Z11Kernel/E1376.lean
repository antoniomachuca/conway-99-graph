import Conway.Z11Kernel
import Conway.Z11Kernel.L1377
import Conway.Z11Kernel.E1378
import Conway.Z11Kernel.L1420

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1376 : rowOpen [345264] 6 2860 4 6 [2] = true := by
  decide +kernel

theorem step_1376_0 : step 0 [345264] 6 2860 4 6 5 [2] = some (7, 2860, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1376_1 : step 1 [345264] 6 2860 4 6 5 [2] = some (7, 49516, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1376_2 : step 2 [345264] 6 2860 4 6 5 [2] = some (7, 96172, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1376_3 : step 3 [345264] 6 2860 4 6 5 [2] = none := by
  decide +kernel

theorem step_1376_4 : step 4 [345264] 6 2860 4 6 5 [2] = none := by
  decide +kernel

theorem step_1376_5 : step 5 [345264] 6 2860 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1376 : search 185 [345264] 6 2860 4 6 5 9 [2] =
    (((((search 184 [345264] 7 2860 4 6 5 9 [2] ++ search 184 [345264] 7 49516 3 5 5 9 [1]) ++ search 184 [345264] 7 96172 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1376]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1376_0, step_1376_1, step_1376_2, step_1376_3, step_1376_4, step_1376_5]

theorem empty_1376 : search 185 [345264] 6 2860 4 6 5 9 [2] = [] := by
  rw [shape_1376]
  rw [leaf_1377, empty_1378, leaf_1420]
  rfl
