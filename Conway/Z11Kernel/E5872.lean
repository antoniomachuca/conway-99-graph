import Conway.Z11Kernel
import Conway.Z11Kernel.L5873
import Conway.Z11Kernel.L5874
import Conway.Z11Kernel.E5875
import Conway.Z11Kernel.L5895
import Conway.Z11Kernel.L5896
import Conway.Z11Kernel.L5897

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5872 : rowOpen [2015584, 959474] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_5872_0 : step 0 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_5872_1 : step 1 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_5872_2 : step 2 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5872_3 : step 3 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_5872_4 : step 4 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_5872_5 : step 5 [2015584, 959474] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_5872 : search 179 [2015584, 959474] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 959474] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 959474] 5 1730 9 25 5 9 [9, 12]) ++ search 178 [2015584, 959474] 5 3026 8 22 5 9 [8, 10]) ++ search 178 [2015584, 959474] 5 4322 7 17 5 9 [7, 8]) ++ search 178 [2015584, 959474] 5 5618 6 10 5 9 [6, 6]) ++ search 178 [2015584, 959474] 5 6914 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5872]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5872_0, step_5872_1, step_5872_2, step_5872_3, step_5872_4, step_5872_5]

theorem empty_5872 : search 179 [2015584, 959474] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_5872]
  rw [leaf_5873, leaf_5874, empty_5875, leaf_5895, leaf_5896, leaf_5897]
  rfl
