import Conway.Z11Kernel
import Conway.Z11Kernel.L6802
import Conway.Z11Kernel.L6803
import Conway.Z11Kernel.E6804
import Conway.Z11Kernel.L6817
import Conway.Z11Kernel.L6818

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6801 : rowOpen [2015584, 2346194] 6 23762 7 17 [7, 11] = true := by
  decide +kernel

theorem step_6801_0 : step 0 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = some (7, 23762, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_6801_1 : step 1 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = some (7, 70418, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_6801_2 : step 2 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = some (7, 117074, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6801_3 : step 3 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = some (7, 163730, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_6801_4 : step 4 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = some (7, 210386, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_6801_5 : step 5 [2015584, 2346194] 6 23762 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_6801 : search 177 [2015584, 2346194] 6 23762 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 2346194] 7 23762 7 17 5 9 [7, 11] ++ search 176 [2015584, 2346194] 7 70418 6 16 5 9 [6, 9]) ++ search 176 [2015584, 2346194] 7 117074 5 13 5 9 [5, 7]) ++ search 176 [2015584, 2346194] 7 163730 4 8 5 9 [4, 5]) ++ search 176 [2015584, 2346194] 7 210386 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6801]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6801_0, step_6801_1, step_6801_2, step_6801_3, step_6801_4, step_6801_5]

theorem empty_6801 : search 177 [2015584, 2346194] 6 23762 7 17 5 9 [7, 11] = [] := by
  rw [shape_6801]
  rw [leaf_6802, leaf_6803, empty_6804, leaf_6817, leaf_6818]
  rfl
