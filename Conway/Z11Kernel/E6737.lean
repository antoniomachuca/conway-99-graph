import Conway.Z11Kernel
import Conway.Z11Kernel.L6738
import Conway.Z11Kernel.E6739
import Conway.Z11Kernel.E6789

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6737 : rowOpen [2015584] 7 106706 3 5 [3] = true := by
  decide +kernel

theorem step_6737_0 : step 0 [2015584] 7 106706 3 5 5 [3] = some (8, 106706, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_6737_1 : step 1 [2015584] 7 106706 3 5 5 [3] = some (8, 386642, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6737_2 : step 2 [2015584] 7 106706 3 5 5 [3] = some (8, 666578, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6737_3 : step 3 [2015584] 7 106706 3 5 5 [3] = none := by
  decide +kernel

theorem step_6737_4 : step 4 [2015584] 7 106706 3 5 5 [3] = none := by
  decide +kernel

theorem step_6737_5 : step 5 [2015584] 7 106706 3 5 5 [3] = none := by
  decide +kernel

theorem shape_6737 : search 184 [2015584] 7 106706 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 106706 3 5 5 9 [3] ++ search 183 [2015584] 8 386642 2 4 5 9 [2]) ++ search 183 [2015584] 8 666578 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6737]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6737_0, step_6737_1, step_6737_2, step_6737_3, step_6737_4, step_6737_5]

theorem empty_6737 : search 184 [2015584] 7 106706 3 5 5 9 [3] = [] := by
  rw [shape_6737]
  rw [leaf_6738, empty_6739, empty_6789]
  rfl
