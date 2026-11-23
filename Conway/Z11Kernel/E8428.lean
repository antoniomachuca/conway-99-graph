import Conway.Z11Kernel
import Conway.Z11Kernel.L8429
import Conway.Z11Kernel.E8430
import Conway.Z11Kernel.L8465
import Conway.Z11Kernel.L8466
import Conway.Z11Kernel.L8467
import Conway.Z11Kernel.L8468

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8428 : rowOpen [2015584, 3472634] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8428_0 : step 0 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8428_1 : step 1 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_8428_2 : step 2 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_8428_3 : step 3 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_8428_4 : step 4 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_8428_5 : step 5 [2015584, 3472634] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_8428 : search 180 [2015584, 3472634] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3472634] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3472634] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 3472634] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 3472634] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 3472634] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 3472634] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8428]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8428_0, step_8428_1, step_8428_2, step_8428_3, step_8428_4, step_8428_5]

theorem empty_8428 : search 180 [2015584, 3472634] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8428]
  rw [leaf_8429, empty_8430, leaf_8465, leaf_8466, leaf_8467, leaf_8468]
  rfl
