import Conway.Z11Kernel
import Conway.Z11Kernel.L4633
import Conway.Z11Kernel.L4634
import Conway.Z11Kernel.L4635
import Conway.Z11Kernel.E4636
import Conway.Z11Kernel.L4646
import Conway.Z11Kernel.L4647

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4632 : rowOpen [2015584, 7342274] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_4632_0 : step 0 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4632_1 : step 1 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_4632_2 : step 2 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 12]) := by
  decide +kernel

theorem step_4632_3 : step 3 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4632_4 : step 4 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 10]) := by
  decide +kernel

theorem step_4632_5 : step 5 [2015584, 7342274] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 9]) := by
  decide +kernel

theorem shape_4632 : search 179 [2015584, 7342274] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 7342274] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 7342274] 5 1730 9 25 5 9 [9, 13]) ++ search 178 [2015584, 7342274] 5 3026 8 22 5 9 [8, 12]) ++ search 178 [2015584, 7342274] 5 4322 7 17 5 9 [7, 11]) ++ search 178 [2015584, 7342274] 5 5618 6 10 5 9 [6, 10]) ++ search 178 [2015584, 7342274] 5 6914 5 1 5 9 [5, 9]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4632]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4632_0, step_4632_1, step_4632_2, step_4632_3, step_4632_4, step_4632_5]

theorem empty_4632 : search 179 [2015584, 7342274] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_4632]
  rw [leaf_4633, leaf_4634, leaf_4635, empty_4636, leaf_4646, leaf_4647]
  rfl
