import Conway.Z11Kernel
import Conway.Z11Kernel.E1017
import Conway.Z11Kernel.E1029
import Conway.Z11Kernel.E1036
import Conway.Z11Kernel.L1042
import Conway.Z11Kernel.L1043
import Conway.Z11Kernel.L1044

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1016 : rowOpen [345264, 345244] 3 14 10 26 [12, 12] = true := by
  decide +kernel

theorem step_1016_0 : step 0 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 14, 10, 26, 5, [12, 12]) := by
  decide +kernel

theorem step_1016_1 : step 1 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 230, 9, 25, 5, [10, 10]) := by
  decide +kernel

theorem step_1016_2 : step 2 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 446, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_1016_3 : step 3 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 662, 7, 17, 5, [6, 6]) := by
  decide +kernel

theorem step_1016_4 : step 4 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 878, 6, 10, 5, [4, 4]) := by
  decide +kernel

theorem step_1016_5 : step 5 [345264, 345244] 3 14 10 26 5 [12, 12] = some (4, 1094, 5, 1, 5, [2, 2]) := by
  decide +kernel

theorem shape_1016 : search 180 [345264, 345244] 3 14 10 26 5 9 [12, 12] =
    (((((search 179 [345264, 345244] 4 14 10 26 5 9 [12, 12] ++ search 179 [345264, 345244] 4 230 9 25 5 9 [10, 10]) ++ search 179 [345264, 345244] 4 446 8 22 5 9 [8, 8]) ++ search 179 [345264, 345244] 4 662 7 17 5 9 [6, 6]) ++ search 179 [345264, 345244] 4 878 6 10 5 9 [4, 4]) ++ search 179 [345264, 345244] 4 1094 5 1 5 9 [2, 2]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1016]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1016_0, step_1016_1, step_1016_2, step_1016_3, step_1016_4, step_1016_5]

theorem empty_1016 : search 180 [345264, 345244] 3 14 10 26 5 9 [12, 12] = [] := by
  rw [shape_1016]
  rw [empty_1017, empty_1029, empty_1036, leaf_1042, leaf_1043, leaf_1044]
  rfl
