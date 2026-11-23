import Conway.Z11Kernel
import Conway.Z11Kernel.L5505
import Conway.Z11Kernel.E5506
import Conway.Z11Kernel.L5552
import Conway.Z11Kernel.L5553
import Conway.Z11Kernel.E5554

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5504 : rowOpen [2015584] 7 65234 5 17 [5] = true := by
  decide +kernel

theorem step_5504_0 : step 0 [2015584] 7 65234 5 17 5 [5] = some (8, 65234, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5504_1 : step 1 [2015584] 7 65234 5 17 5 [5] = some (8, 345170, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5504_2 : step 2 [2015584] 7 65234 5 17 5 [5] = some (8, 625106, 3, 13, 5, [3]) := by
  decide +kernel

theorem step_5504_3 : step 3 [2015584] 7 65234 5 17 5 [5] = some (8, 905042, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5504_4 : step 4 [2015584] 7 65234 5 17 5 [5] = some (8, 1184978, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_5504_5 : step 5 [2015584] 7 65234 5 17 5 [5] = none := by
  decide +kernel

theorem shape_5504 : search 184 [2015584] 7 65234 5 17 5 9 [5] =
    (((((search 183 [2015584] 8 65234 5 17 5 9 [5] ++ search 183 [2015584] 8 345170 4 16 5 9 [4]) ++ search 183 [2015584] 8 625106 3 13 5 9 [3]) ++ search 183 [2015584] 8 905042 2 8 5 9 [2]) ++ search 183 [2015584] 8 1184978 1 1 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5504]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5504_0, step_5504_1, step_5504_2, step_5504_3, step_5504_4, step_5504_5]

theorem empty_5504 : search 184 [2015584] 7 65234 5 17 5 9 [5] = [] := by
  rw [shape_5504]
  rw [leaf_5505, empty_5506, leaf_5552, leaf_5553, empty_5554]
  rfl
