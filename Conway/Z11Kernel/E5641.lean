import Conway.Z11Kernel
import Conway.Z11Kernel.E5642

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5641 : rowOpen [2015584] 8 998354 0 0 [0] = true := by
  decide +kernel

theorem step_5641_0 : step 0 [2015584] 8 998354 0 0 5 [0] = some (9, 998354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5641_1 : step 1 [2015584] 8 998354 0 0 5 [0] = none := by
  decide +kernel

theorem step_5641_2 : step 2 [2015584] 8 998354 0 0 5 [0] = none := by
  decide +kernel

theorem step_5641_3 : step 3 [2015584] 8 998354 0 0 5 [0] = none := by
  decide +kernel

theorem step_5641_4 : step 4 [2015584] 8 998354 0 0 5 [0] = none := by
  decide +kernel

theorem step_5641_5 : step 5 [2015584] 8 998354 0 0 5 [0] = none := by
  decide +kernel

theorem shape_5641 : search 183 [2015584] 8 998354 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 998354 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5641]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5641_0, step_5641_1, step_5641_2, step_5641_3, step_5641_4, step_5641_5]

theorem empty_5641 : search 183 [2015584] 8 998354 0 0 5 9 [0] = [] := by
  rw [shape_5641]
  rw [empty_5642]
  rfl
