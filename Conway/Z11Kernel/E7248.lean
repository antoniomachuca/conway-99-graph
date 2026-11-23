import Conway.Z11Kernel
import Conway.Z11Kernel.L7249
import Conway.Z11Kernel.L7250
import Conway.Z11Kernel.L7251
import Conway.Z11Kernel.E7252

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7248 : rowOpen [2015584] 8 429626 3 9 [3] = true := by
  decide +kernel

theorem step_7248_0 : step 0 [2015584] 8 429626 3 9 5 [3] = some (9, 429626, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7248_1 : step 1 [2015584] 8 429626 3 9 5 [3] = some (9, 2109242, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_7248_2 : step 2 [2015584] 8 429626 3 9 5 [3] = some (9, 3788858, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_7248_3 : step 3 [2015584] 8 429626 3 9 5 [3] = some (9, 5468474, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7248_4 : step 4 [2015584] 8 429626 3 9 5 [3] = none := by
  decide +kernel

theorem step_7248_5 : step 5 [2015584] 8 429626 3 9 5 [3] = none := by
  decide +kernel

theorem shape_7248 : search 183 [2015584] 8 429626 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 429626 3 9 5 9 [3] ++ search 182 [2015584] 9 2109242 2 8 5 9 [2]) ++ search 182 [2015584] 9 3788858 1 5 5 9 [1]) ++ search 182 [2015584] 9 5468474 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7248]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7248_0, step_7248_1, step_7248_2, step_7248_3, step_7248_4, step_7248_5]

theorem empty_7248 : search 183 [2015584] 8 429626 3 9 5 9 [3] = [] := by
  rw [shape_7248]
  rw [leaf_7249, leaf_7250, leaf_7251, empty_7252]
  rfl
