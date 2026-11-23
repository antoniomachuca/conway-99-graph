import Conway.Z11Kernel
import Conway.Z11Kernel.L6440
import Conway.Z11Kernel.E6441
import Conway.Z11Kernel.L6463
import Conway.Z11Kernel.L6464
import Conway.Z11Kernel.L6465

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6439 : rowOpen [2015584, 952994] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6439_0 : step 0 [2015584, 952994] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6439_1 : step 1 [2015584, 952994] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6439_2 : step 2 [2015584, 952994] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_6439_3 : step 3 [2015584, 952994] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 5]) := by
  decide +kernel

theorem step_6439_4 : step 4 [2015584, 952994] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 2]) := by
  decide +kernel

theorem step_6439_5 : step 5 [2015584, 952994] 4 434 10 26 5 [10, 14] = none := by
  decide +kernel

theorem shape_6439 : search 179 [2015584, 952994] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 952994] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 952994] 5 1730 9 25 5 9 [9, 11]) ++ search 178 [2015584, 952994] 5 3026 8 22 5 9 [8, 8]) ++ search 178 [2015584, 952994] 5 4322 7 17 5 9 [7, 5]) ++ search 178 [2015584, 952994] 5 5618 6 10 5 9 [6, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6439]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6439_0, step_6439_1, step_6439_2, step_6439_3, step_6439_4, step_6439_5]

theorem empty_6439 : search 179 [2015584, 952994] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6439]
  rw [leaf_6440, empty_6441, leaf_6463, leaf_6464, leaf_6465]
  rfl
