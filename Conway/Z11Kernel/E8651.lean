import Conway.Z11Kernel
import Conway.Z11Kernel.L8652
import Conway.Z11Kernel.E8653
import Conway.Z11Kernel.E8721
import Conway.Z11Kernel.L8775

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8651 : rowOpen [2015584] 5 3458 6 10 [6] = true := by
  decide +kernel

theorem step_8651_0 : step 0 [2015584] 5 3458 6 10 5 [6] = some (6, 3458, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_8651_1 : step 1 [2015584] 5 3458 6 10 5 [6] = some (6, 11234, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_8651_2 : step 2 [2015584] 5 3458 6 10 5 [6] = some (6, 19010, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_8651_3 : step 3 [2015584] 5 3458 6 10 5 [6] = some (6, 26786, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_8651_4 : step 4 [2015584] 5 3458 6 10 5 [6] = none := by
  decide +kernel

theorem step_8651_5 : step 5 [2015584] 5 3458 6 10 5 [6] = none := by
  decide +kernel

theorem shape_8651 : search 186 [2015584] 5 3458 6 10 5 9 [6] =
    (((((search 185 [2015584] 6 3458 6 10 5 9 [6] ++ search 185 [2015584] 6 11234 5 9 5 9 [5]) ++ search 185 [2015584] 6 19010 4 6 5 9 [4]) ++ search 185 [2015584] 6 26786 3 1 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8651]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8651_0, step_8651_1, step_8651_2, step_8651_3, step_8651_4, step_8651_5]

theorem empty_8651 : search 186 [2015584] 5 3458 6 10 5 9 [6] = [] := by
  rw [shape_8651]
  rw [leaf_8652, empty_8653, empty_8721, leaf_8775]
  rfl
