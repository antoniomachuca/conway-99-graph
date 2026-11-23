import Conway.Z11Kernel
import Conway.Z11Kernel.E8423
import Conway.Z11Kernel.L8476
import Conway.Z11Kernel.E8477

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8422 : rowOpen [2015584] 7 113402 2 4 [2] = true := by
  decide +kernel

theorem step_8422_0 : step 0 [2015584] 7 113402 2 4 5 [2] = some (8, 113402, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8422_1 : step 1 [2015584] 7 113402 2 4 5 [2] = some (8, 393338, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8422_2 : step 2 [2015584] 7 113402 2 4 5 [2] = some (8, 673274, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8422_3 : step 3 [2015584] 7 113402 2 4 5 [2] = none := by
  decide +kernel

theorem step_8422_4 : step 4 [2015584] 7 113402 2 4 5 [2] = none := by
  decide +kernel

theorem step_8422_5 : step 5 [2015584] 7 113402 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8422 : search 184 [2015584] 7 113402 2 4 5 9 [2] =
    (((((search 183 [2015584] 8 113402 2 4 5 9 [2] ++ search 183 [2015584] 8 393338 1 3 5 9 [1]) ++ search 183 [2015584] 8 673274 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8422]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8422_0, step_8422_1, step_8422_2, step_8422_3, step_8422_4, step_8422_5]

theorem empty_8422 : search 184 [2015584] 7 113402 2 4 5 9 [2] = [] := by
  rw [shape_8422]
  rw [empty_8423, leaf_8476, empty_8477]
  rfl
