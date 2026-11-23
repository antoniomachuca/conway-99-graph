import Conway.Z11Kernel
import Conway.Z11Kernel.L7204
import Conway.Z11Kernel.L7205
import Conway.Z11Kernel.L7206
import Conway.Z11Kernel.E7207
import Conway.Z11Kernel.L7230

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7203 : rowOpen [2015584, 5935034] 5 4106 8 20 [8, 12] = true := by
  decide +kernel

theorem step_7203_0 : step 0 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = some (6, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7203_1 : step 1 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = some (6, 11882, 7, 19, 5, [7, 11]) := by
  decide +kernel

theorem step_7203_2 : step 2 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = some (6, 19658, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_7203_3 : step 3 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = some (6, 27434, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_7203_4 : step 4 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = some (6, 35210, 4, 4, 5, [4, 8]) := by
  decide +kernel

theorem step_7203_5 : step 5 [2015584, 5935034] 5 4106 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_7203 : search 178 [2015584, 5935034] 5 4106 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 5935034] 6 4106 8 20 5 9 [8, 12] ++ search 177 [2015584, 5935034] 6 11882 7 19 5 9 [7, 11]) ++ search 177 [2015584, 5935034] 6 19658 6 16 5 9 [6, 10]) ++ search 177 [2015584, 5935034] 6 27434 5 11 5 9 [5, 9]) ++ search 177 [2015584, 5935034] 6 35210 4 4 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7203]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7203_0, step_7203_1, step_7203_2, step_7203_3, step_7203_4, step_7203_5]

theorem empty_7203 : search 178 [2015584, 5935034] 5 4106 8 20 5 9 [8, 12] = [] := by
  rw [shape_7203]
  rw [leaf_7204, leaf_7205, leaf_7206, empty_7207, leaf_7230]
  rfl
