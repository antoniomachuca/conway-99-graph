import Conway.Z11Kernel
import Conway.Z11Kernel.E3509
import Conway.Z11Kernel.L3515
import Conway.Z11Kernel.L3516

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3508 : rowOpen [2015584, 3999674, 4062314] 3 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3508_0 : step 0 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = some (4, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3508_1 : step 1 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_3508_2 : step 2 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = some (4, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_3508_3 : step 3 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_3508_4 : step 4 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = some (4, 979, 5, 3, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_3508_5 : step 5 [2015584, 3999674, 4062314] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3508 : search 173 [2015584, 3999674, 4062314] 3 115 9 23 5 9 [9, 19, 17] =
    (((((search 172 [2015584, 3999674, 4062314] 4 115 9 23 5 9 [9, 19, 17] ++ []) ++ search 172 [2015584, 3999674, 4062314] 4 547 7 17 5 9 [7, 17, 11]) ++ []) ++ search 172 [2015584, 3999674, 4062314] 4 979 5 3 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3508]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3508_0, step_3508_1, step_3508_2, step_3508_3, step_3508_4, step_3508_5]

theorem empty_3508 : search 173 [2015584, 3999674, 4062314] 3 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3508]
  rw [empty_3509, leaf_3515, leaf_3516]
  rfl
