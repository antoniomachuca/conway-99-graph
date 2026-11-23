import Conway.Z11Kernel
import Conway.Z11Kernel.L6135
import Conway.Z11Kernel.L6136
import Conway.Z11Kernel.L6137
import Conway.Z11Kernel.E6138

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6134 : rowOpen [2015584] 8 657506 3 9 [3] = true := by
  decide +kernel

theorem step_6134_0 : step 0 [2015584] 8 657506 3 9 5 [3] = some (9, 657506, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6134_1 : step 1 [2015584] 8 657506 3 9 5 [3] = some (9, 2337122, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_6134_2 : step 2 [2015584] 8 657506 3 9 5 [3] = some (9, 4016738, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_6134_3 : step 3 [2015584] 8 657506 3 9 5 [3] = some (9, 5696354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6134_4 : step 4 [2015584] 8 657506 3 9 5 [3] = none := by
  decide +kernel

theorem step_6134_5 : step 5 [2015584] 8 657506 3 9 5 [3] = none := by
  decide +kernel

theorem shape_6134 : search 183 [2015584] 8 657506 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 657506 3 9 5 9 [3] ++ search 182 [2015584] 9 2337122 2 8 5 9 [2]) ++ search 182 [2015584] 9 4016738 1 5 5 9 [1]) ++ search 182 [2015584] 9 5696354 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6134]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6134_0, step_6134_1, step_6134_2, step_6134_3, step_6134_4, step_6134_5]

theorem empty_6134 : search 183 [2015584] 8 657506 3 9 5 9 [3] = [] := by
  rw [shape_6134]
  rw [leaf_6135, leaf_6136, leaf_6137, empty_6138]
  rfl
