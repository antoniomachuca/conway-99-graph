import Conway.Z11Kernel
import Conway.Z11Kernel.L1117
import Conway.Z11Kernel.E1118
import Conway.Z11Kernel.L1124

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1116 : rowOpen [345264, 3696424] 2 2 12 30 [20, 14] = true := by
  decide +kernel

theorem step_1116_0 : step 0 [345264, 3696424] 2 2 12 30 5 [20, 14] = some (3, 2, 12, 30, 5, [20, 14]) := by
  decide +kernel

theorem step_1116_1 : step 1 [345264, 3696424] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1116_2 : step 2 [345264, 3696424] 2 2 12 30 5 [20, 14] = some (3, 74, 10, 24, 5, [16, 14]) := by
  decide +kernel

theorem step_1116_3 : step 3 [345264, 3696424] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1116_4 : step 4 [345264, 3696424] 2 2 12 30 5 [20, 14] = some (3, 146, 8, 10, 5, [12, 14]) := by
  decide +kernel

theorem step_1116_5 : step 5 [345264, 3696424] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem shape_1116 : search 181 [345264, 3696424] 2 2 12 30 5 9 [20, 14] =
    (((((search 180 [345264, 3696424] 3 2 12 30 5 9 [20, 14] ++ []) ++ search 180 [345264, 3696424] 3 74 10 24 5 9 [16, 14]) ++ []) ++ search 180 [345264, 3696424] 3 146 8 10 5 9 [12, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1116]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1116_0, step_1116_1, step_1116_2, step_1116_3, step_1116_4, step_1116_5]

theorem empty_1116 : search 181 [345264, 3696424] 2 2 12 30 5 9 [20, 14] = [] := by
  rw [shape_1116]
  rw [leaf_1117, empty_1118, leaf_1124]
  rfl
