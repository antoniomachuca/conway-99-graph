import Conway.Z11Kernel
import Conway.Z11Kernel.L2907
import Conway.Z11Kernel.L2908
import Conway.Z11Kernel.L2909
import Conway.Z11Kernel.E2910

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2906 : rowOpen [2015584, 5483594] 7 58970 4 10 [4, 6] = true := by
  decide +kernel

theorem step_2906_0 : step 0 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = some (8, 58970, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_2906_1 : step 1 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = some (8, 338906, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_2906_2 : step 2 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = some (8, 618842, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_2906_3 : step 3 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = some (8, 898778, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_2906_4 : step 4 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_2906_5 : step 5 [2015584, 5483594] 7 58970 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_2906 : search 176 [2015584, 5483594] 7 58970 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5483594] 8 58970 4 10 5 9 [4, 6] ++ search 175 [2015584, 5483594] 8 338906 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5483594] 8 618842 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5483594] 8 898778 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2906]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2906_0, step_2906_1, step_2906_2, step_2906_3, step_2906_4, step_2906_5]

theorem empty_2906 : search 176 [2015584, 5483594] 7 58970 4 10 5 9 [4, 6] = [] := by
  rw [shape_2906]
  rw [leaf_2907, leaf_2908, leaf_2909, empty_2910]
  rfl
