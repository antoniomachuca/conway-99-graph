import Conway.Z11Kernel
import Conway.Z11Kernel.L3916
import Conway.Z11Kernel.E3917

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3915 : rowOpen [2015584] 7 167402 2 2 [2] = true := by
  decide +kernel

theorem step_3915_0 : step 0 [2015584] 7 167402 2 2 5 [2] = some (8, 167402, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_3915_1 : step 1 [2015584] 7 167402 2 2 5 [2] = some (8, 447338, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3915_2 : step 2 [2015584] 7 167402 2 2 5 [2] = none := by
  decide +kernel

theorem step_3915_3 : step 3 [2015584] 7 167402 2 2 5 [2] = none := by
  decide +kernel

theorem step_3915_4 : step 4 [2015584] 7 167402 2 2 5 [2] = none := by
  decide +kernel

theorem step_3915_5 : step 5 [2015584] 7 167402 2 2 5 [2] = none := by
  decide +kernel

theorem shape_3915 : search 184 [2015584] 7 167402 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 167402 2 2 5 9 [2] ++ search 183 [2015584] 8 447338 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3915]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3915_0, step_3915_1, step_3915_2, step_3915_3, step_3915_4, step_3915_5]

theorem empty_3915 : search 184 [2015584] 7 167402 2 2 5 9 [2] = [] := by
  rw [shape_3915]
  rw [leaf_3916, empty_3917]
  rfl
