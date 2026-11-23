import Conway.Z11Kernel
import Conway.Z11Kernel.L3532
import Conway.Z11Kernel.E3533
import Conway.Z11Kernel.E3581

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3531 : rowOpen [2015584] 7 127226 3 5 [3] = true := by
  decide +kernel

theorem step_3531_0 : step 0 [2015584] 7 127226 3 5 5 [3] = some (8, 127226, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_3531_1 : step 1 [2015584] 7 127226 3 5 5 [3] = some (8, 407162, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3531_2 : step 2 [2015584] 7 127226 3 5 5 [3] = some (8, 687098, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3531_3 : step 3 [2015584] 7 127226 3 5 5 [3] = none := by
  decide +kernel

theorem step_3531_4 : step 4 [2015584] 7 127226 3 5 5 [3] = none := by
  decide +kernel

theorem step_3531_5 : step 5 [2015584] 7 127226 3 5 5 [3] = none := by
  decide +kernel

theorem shape_3531 : search 184 [2015584] 7 127226 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 127226 3 5 5 9 [3] ++ search 183 [2015584] 8 407162 2 4 5 9 [2]) ++ search 183 [2015584] 8 687098 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3531]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3531_0, step_3531_1, step_3531_2, step_3531_3, step_3531_4, step_3531_5]

theorem empty_3531 : search 184 [2015584] 7 127226 3 5 5 9 [3] = [] := by
  rw [shape_3531]
  rw [leaf_3532, empty_3533, empty_3581]
  rfl
