import Conway.Z11Kernel
import Conway.Z11Kernel.L2895
import Conway.Z11Kernel.L2896
import Conway.Z11Kernel.L2897
import Conway.Z11Kernel.E2898
import Conway.Z11Kernel.L2931
import Conway.Z11Kernel.L2932

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2894 : rowOpen [2015584, 5483594] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2894_0 : step 0 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2894_1 : step 1 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_2894_2 : step 2 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_2894_3 : step 3 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2894_4 : step 4 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_2894_5 : step 5 [2015584, 5483594] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_2894 : search 180 [2015584, 5483594] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 5483594] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 5483594] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 5483594] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 5483594] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 5483594] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 5483594] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2894]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2894_0, step_2894_1, step_2894_2, step_2894_3, step_2894_4, step_2894_5]

theorem empty_2894 : search 180 [2015584, 5483594] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2894]
  rw [leaf_2895, leaf_2896, leaf_2897, empty_2898, leaf_2931, leaf_2932]
  rfl
