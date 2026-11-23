import Conway.Z11Kernel
import Conway.Z11Kernel.L5517
import Conway.Z11Kernel.L5518
import Conway.Z11Kernel.E5519
import Conway.Z11Kernel.L5539
import Conway.Z11Kernel.L5540
import Conway.Z11Kernel.L5541

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5516 : rowOpen [2015584, 7063634] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_5516_0 : step 0 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_5516_1 : step 1 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_5516_2 : step 2 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5516_3 : step 3 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_5516_4 : step 4 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_5516_5 : step 5 [2015584, 7063634] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_5516 : search 179 [2015584, 7063634] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 7063634] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 7063634] 5 1730 9 25 5 9 [9, 12]) ++ search 178 [2015584, 7063634] 5 3026 8 22 5 9 [8, 10]) ++ search 178 [2015584, 7063634] 5 4322 7 17 5 9 [7, 8]) ++ search 178 [2015584, 7063634] 5 5618 6 10 5 9 [6, 6]) ++ search 178 [2015584, 7063634] 5 6914 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5516]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5516_0, step_5516_1, step_5516_2, step_5516_3, step_5516_4, step_5516_5]

theorem empty_5516 : search 179 [2015584, 7063634] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_5516]
  rw [leaf_5517, leaf_5518, empty_5519, leaf_5539, leaf_5540, leaf_5541]
  rfl
