import Conway.Z11Kernel
import Conway.Z11Kernel.E4176
import Conway.Z11Kernel.E4472
import Conway.Z11Kernel.E5032
import Conway.Z11Kernel.E6127
import Conway.Z11Kernel.E6681
import Conway.Z11Kernel.L6968

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4175 : rowOpen [2015584] 4 434 10 26 [10] = true := by
  decide +kernel

theorem step_4175_0 : step 0 [2015584] 4 434 10 26 5 [10] = some (5, 434, 10, 26, 5, [10]) := by
  decide +kernel

theorem step_4175_1 : step 1 [2015584] 4 434 10 26 5 [10] = some (5, 1730, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_4175_2 : step 2 [2015584] 4 434 10 26 5 [10] = some (5, 3026, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_4175_3 : step 3 [2015584] 4 434 10 26 5 [10] = some (5, 4322, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_4175_4 : step 4 [2015584] 4 434 10 26 5 [10] = some (5, 5618, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_4175_5 : step 5 [2015584] 4 434 10 26 5 [10] = some (5, 6914, 5, 1, 5, [5]) := by
  decide +kernel

theorem shape_4175 : search 187 [2015584] 4 434 10 26 5 9 [10] =
    (((((search 186 [2015584] 5 434 10 26 5 9 [10] ++ search 186 [2015584] 5 1730 9 25 5 9 [9]) ++ search 186 [2015584] 5 3026 8 22 5 9 [8]) ++ search 186 [2015584] 5 4322 7 17 5 9 [7]) ++ search 186 [2015584] 5 5618 6 10 5 9 [6]) ++ search 186 [2015584] 5 6914 5 1 5 9 [5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4175]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4175_0, step_4175_1, step_4175_2, step_4175_3, step_4175_4, step_4175_5]

theorem empty_4175 : search 187 [2015584] 4 434 10 26 5 9 [10] = [] := by
  rw [shape_4175]
  rw [empty_4176, empty_4472, empty_5032, empty_6127, empty_6681, leaf_6968]
  rfl
