import Conway.Z11Kernel
import Conway.Z11Kernel.L8052
import Conway.Z11Kernel.E8053
import Conway.Z11Kernel.L8086
import Conway.Z11Kernel.L8087
import Conway.Z11Kernel.L8088
import Conway.Z11Kernel.L8089

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8051 : rowOpen [2015584, 3479114] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8051_0 : step 0 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8051_1 : step 1 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_8051_2 : step 2 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_8051_3 : step 3 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_8051_4 : step 4 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_8051_5 : step 5 [2015584, 3479114] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_8051 : search 180 [2015584, 3479114] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3479114] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3479114] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 3479114] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 3479114] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 3479114] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 3479114] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8051]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8051_0, step_8051_1, step_8051_2, step_8051_3, step_8051_4, step_8051_5]

theorem empty_8051 : search 180 [2015584, 3479114] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8051]
  rw [leaf_8052, empty_8053, leaf_8086, leaf_8087, leaf_8088, leaf_8089]
  rfl
