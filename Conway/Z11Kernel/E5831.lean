import Conway.Z11Kernel
import Conway.Z11Kernel.L5832
import Conway.Z11Kernel.E5833
import Conway.Z11Kernel.L5849
import Conway.Z11Kernel.L5850

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5831 : rowOpen [2015584, 5158514] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5831_0 : step 0 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5831_1 : step 1 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5831_2 : step 2 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 4]) := by
  decide +kernel

theorem step_5831_3 : step 3 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 1]) := by
  decide +kernel

theorem step_5831_4 : step 4 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem step_5831_5 : step 5 [2015584, 5158514] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5831 : search 178 [2015584, 5158514] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 5158514] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 5158514] 6 10802 7 21 5 9 [7, 7]) ++ search 177 [2015584, 5158514] 6 18578 6 18 5 9 [6, 4]) ++ search 177 [2015584, 5158514] 6 26354 5 13 5 9 [5, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5831]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5831_0, step_5831_1, step_5831_2, step_5831_3, step_5831_4, step_5831_5]

theorem empty_5831 : search 178 [2015584, 5158514] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5831]
  rw [leaf_5832, empty_5833, leaf_5849, leaf_5850]
  rfl
