import Conway.Z11Kernel
import Conway.Z11Kernel.L3865
import Conway.Z11Kernel.L3866
import Conway.Z11Kernel.L3867
import Conway.Z11Kernel.E3868
import Conway.Z11Kernel.L3905
import Conway.Z11Kernel.L3906

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3864 : rowOpen [2015584, 2593514] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_3864_0 : step 0 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_3864_1 : step 1 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_3864_2 : step 2 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_3864_3 : step 3 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3864_4 : step 4 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_3864_5 : step 5 [2015584, 2593514] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_3864 : search 180 [2015584, 2593514] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2593514] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2593514] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 2593514] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 2593514] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 2593514] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 2593514] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3864]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3864_0, step_3864_1, step_3864_2, step_3864_3, step_3864_4, step_3864_5]

theorem empty_3864 : search 180 [2015584, 2593514] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_3864]
  rw [leaf_3865, leaf_3866, leaf_3867, empty_3868, leaf_3905, leaf_3906]
  rfl
