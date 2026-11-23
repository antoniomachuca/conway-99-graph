import Conway.Z11Kernel
import Conway.Z11Kernel.L5456
import Conway.Z11Kernel.L5457
import Conway.Z11Kernel.L5458
import Conway.Z11Kernel.E5459
import Conway.Z11Kernel.L5503

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5455 : rowOpen [2015584] 7 18578 6 18 [6] = true := by
  decide +kernel

theorem step_5455_0 : step 0 [2015584] 7 18578 6 18 5 [6] = some (8, 18578, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_5455_1 : step 1 [2015584] 7 18578 6 18 5 [6] = some (8, 298514, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5455_2 : step 2 [2015584] 7 18578 6 18 5 [6] = some (8, 578450, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_5455_3 : step 3 [2015584] 7 18578 6 18 5 [6] = some (8, 858386, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5455_4 : step 4 [2015584] 7 18578 6 18 5 [6] = some (8, 1138322, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_5455_5 : step 5 [2015584] 7 18578 6 18 5 [6] = none := by
  decide +kernel

theorem shape_5455 : search 184 [2015584] 7 18578 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 18578 6 18 5 9 [6] ++ search 183 [2015584] 8 298514 5 17 5 9 [5]) ++ search 183 [2015584] 8 578450 4 14 5 9 [4]) ++ search 183 [2015584] 8 858386 3 9 5 9 [3]) ++ search 183 [2015584] 8 1138322 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5455]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5455_0, step_5455_1, step_5455_2, step_5455_3, step_5455_4, step_5455_5]

theorem empty_5455 : search 184 [2015584] 7 18578 6 18 5 9 [6] = [] := by
  rw [shape_5455]
  rw [leaf_5456, leaf_5457, leaf_5458, empty_5459, leaf_5503]
  rfl
