import Conway.Z11Kernel
import Conway.Z11Kernel.L7422
import Conway.Z11Kernel.E7423

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7421 : rowOpen [2015584] 8 911738 1 1 [1] = true := by
  decide +kernel

theorem step_7421_0 : step 0 [2015584] 8 911738 1 1 5 [1] = some (9, 911738, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_7421_1 : step 1 [2015584] 8 911738 1 1 5 [1] = some (9, 2591354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7421_2 : step 2 [2015584] 8 911738 1 1 5 [1] = none := by
  decide +kernel

theorem step_7421_3 : step 3 [2015584] 8 911738 1 1 5 [1] = none := by
  decide +kernel

theorem step_7421_4 : step 4 [2015584] 8 911738 1 1 5 [1] = none := by
  decide +kernel

theorem step_7421_5 : step 5 [2015584] 8 911738 1 1 5 [1] = none := by
  decide +kernel

theorem shape_7421 : search 183 [2015584] 8 911738 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 911738 1 1 5 9 [1] ++ search 182 [2015584] 9 2591354 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7421]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7421_0, step_7421_1, step_7421_2, step_7421_3, step_7421_4, step_7421_5]

theorem empty_7421 : search 183 [2015584] 8 911738 1 1 5 9 [1] = [] := by
  rw [shape_7421]
  rw [leaf_7422, empty_7423]
  rfl
