import Conway.Z11Kernel
import Conway.Z11Kernel.L7079
import Conway.Z11Kernel.L7080
import Conway.Z11Kernel.E7081

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7078 : rowOpen [2015584] 8 716042 2 4 [2] = true := by
  decide +kernel

theorem step_7078_0 : step 0 [2015584] 8 716042 2 4 5 [2] = some (9, 716042, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7078_1 : step 1 [2015584] 8 716042 2 4 5 [2] = some (9, 2395658, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_7078_2 : step 2 [2015584] 8 716042 2 4 5 [2] = some (9, 4075274, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7078_3 : step 3 [2015584] 8 716042 2 4 5 [2] = none := by
  decide +kernel

theorem step_7078_4 : step 4 [2015584] 8 716042 2 4 5 [2] = none := by
  decide +kernel

theorem step_7078_5 : step 5 [2015584] 8 716042 2 4 5 [2] = none := by
  decide +kernel

theorem shape_7078 : search 183 [2015584] 8 716042 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 716042 2 4 5 9 [2] ++ search 182 [2015584] 9 2395658 1 3 5 9 [1]) ++ search 182 [2015584] 9 4075274 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7078]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7078_0, step_7078_1, step_7078_2, step_7078_3, step_7078_4, step_7078_5]

theorem empty_7078 : search 183 [2015584] 8 716042 2 4 5 9 [2] = [] := by
  rw [shape_7078]
  rw [leaf_7079, leaf_7080, empty_7081]
  rfl
