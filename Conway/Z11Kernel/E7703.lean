import Conway.Z11Kernel
import Conway.Z11Kernel.L7704
import Conway.Z11Kernel.E7705
import Conway.Z11Kernel.L7737
import Conway.Z11Kernel.L7738
import Conway.Z11Kernel.L7739
import Conway.Z11Kernel.L7740

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7703 : rowOpen [2015584, 5617514] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_7703_0 : step 0 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_7703_1 : step 1 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7703_2 : step 2 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_7703_3 : step 3 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_7703_4 : step 4 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_7703_5 : step 5 [2015584, 5617514] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_7703 : search 180 [2015584, 5617514] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 5617514] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 5617514] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 5617514] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 5617514] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 5617514] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 5617514] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7703]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7703_0, step_7703_1, step_7703_2, step_7703_3, step_7703_4, step_7703_5]

theorem empty_7703 : search 180 [2015584, 5617514] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_7703]
  rw [leaf_7704, empty_7705, leaf_7737, leaf_7738, leaf_7739, leaf_7740]
  rfl
