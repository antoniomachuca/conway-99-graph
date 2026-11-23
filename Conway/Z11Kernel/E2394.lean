import Conway.Z11Kernel
import Conway.Z11Kernel.E2395
import Conway.Z11Kernel.E2642
import Conway.Z11Kernel.E4175
import Conway.Z11Kernel.E6969
import Conway.Z11Kernel.E8547
import Conway.Z11Kernel.L8777

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2394 : rowOpen [2015584] 3 2 12 30 [12] = true := by
  decide +kernel

theorem step_2394_0 : step 0 [2015584] 3 2 12 30 5 [12] = some (4, 2, 12, 30, 5, [12]) := by
  decide +kernel

theorem step_2394_1 : step 1 [2015584] 3 2 12 30 5 [12] = some (4, 218, 11, 29, 5, [11]) := by
  decide +kernel

theorem step_2394_2 : step 2 [2015584] 3 2 12 30 5 [12] = some (4, 434, 10, 26, 5, [10]) := by
  decide +kernel

theorem step_2394_3 : step 3 [2015584] 3 2 12 30 5 [12] = some (4, 650, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_2394_4 : step 4 [2015584] 3 2 12 30 5 [12] = some (4, 866, 8, 14, 5, [8]) := by
  decide +kernel

theorem step_2394_5 : step 5 [2015584] 3 2 12 30 5 [12] = some (4, 1082, 7, 5, 5, [7]) := by
  decide +kernel

theorem shape_2394 : search 188 [2015584] 3 2 12 30 5 9 [12] =
    (((((search 187 [2015584] 4 2 12 30 5 9 [12] ++ search 187 [2015584] 4 218 11 29 5 9 [11]) ++ search 187 [2015584] 4 434 10 26 5 9 [10]) ++ search 187 [2015584] 4 650 9 21 5 9 [9]) ++ search 187 [2015584] 4 866 8 14 5 9 [8]) ++ search 187 [2015584] 4 1082 7 5 5 9 [7]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2394]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2394_0, step_2394_1, step_2394_2, step_2394_3, step_2394_4, step_2394_5]

theorem empty_2394 : search 188 [2015584] 3 2 12 30 5 9 [12] = [] := by
  rw [shape_2394]
  rw [empty_2395, empty_2642, empty_4175, empty_6969, empty_8547, leaf_8777]
  rfl
