import Conway.Z11Kernel
import Conway.Z11Kernel.L2831
import Conway.Z11Kernel.L2832
import Conway.Z11Kernel.L2833
import Conway.Z11Kernel.E2834
import Conway.Z11Kernel.L2884

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2830 : rowOpen [2015584] 7 71498 6 18 [6] = true := by
  decide +kernel

theorem step_2830_0 : step 0 [2015584] 7 71498 6 18 5 [6] = some (8, 71498, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2830_1 : step 1 [2015584] 7 71498 6 18 5 [6] = some (8, 351434, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_2830_2 : step 2 [2015584] 7 71498 6 18 5 [6] = some (8, 631370, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_2830_3 : step 3 [2015584] 7 71498 6 18 5 [6] = some (8, 911306, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2830_4 : step 4 [2015584] 7 71498 6 18 5 [6] = some (8, 1191242, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_2830_5 : step 5 [2015584] 7 71498 6 18 5 [6] = none := by
  decide +kernel

theorem shape_2830 : search 184 [2015584] 7 71498 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 71498 6 18 5 9 [6] ++ search 183 [2015584] 8 351434 5 17 5 9 [5]) ++ search 183 [2015584] 8 631370 4 14 5 9 [4]) ++ search 183 [2015584] 8 911306 3 9 5 9 [3]) ++ search 183 [2015584] 8 1191242 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2830]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2830_0, step_2830_1, step_2830_2, step_2830_3, step_2830_4, step_2830_5]

theorem empty_2830 : search 184 [2015584] 7 71498 6 18 5 9 [6] = [] := by
  rw [shape_2830]
  rw [leaf_2831, leaf_2832, leaf_2833, empty_2834, leaf_2884]
  rfl
