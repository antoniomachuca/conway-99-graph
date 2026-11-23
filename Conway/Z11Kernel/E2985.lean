import Conway.Z11Kernel
import Conway.Z11Kernel.L2986
import Conway.Z11Kernel.L2987
import Conway.Z11Kernel.L2988
import Conway.Z11Kernel.L2989
import Conway.Z11Kernel.L2990

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2985 : rowOpen [2015584, 2684234] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2985_0 : step 0 [2015584, 2684234] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2985_1 : step 1 [2015584, 2684234] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_2985_2 : step 2 [2015584, 2684234] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_2985_3 : step 3 [2015584, 2684234] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_2985_4 : step 4 [2015584, 2684234] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_2985_5 : step 5 [2015584, 2684234] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2985 : search 180 [2015584, 2684234] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 2684234] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 2684234] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 2684234] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 2684234] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 2684234] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2985]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2985_0, step_2985_1, step_2985_2, step_2985_3, step_2985_4, step_2985_5]

theorem empty_2985 : search 180 [2015584, 2684234] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2985]
  rw [leaf_2986, leaf_2987, leaf_2988, leaf_2989, leaf_2990]
  rfl
