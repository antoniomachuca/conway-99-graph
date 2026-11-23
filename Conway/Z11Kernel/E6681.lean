import Conway.Z11Kernel
import Conway.Z11Kernel.L6682
import Conway.Z11Kernel.E6683
import Conway.Z11Kernel.E6830
import Conway.Z11Kernel.L6967

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6681 : rowOpen [2015584] 5 5618 6 10 [6] = true := by
  decide +kernel

theorem step_6681_0 : step 0 [2015584] 5 5618 6 10 5 [6] = some (6, 5618, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_6681_1 : step 1 [2015584] 5 5618 6 10 5 [6] = some (6, 13394, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_6681_2 : step 2 [2015584] 5 5618 6 10 5 [6] = some (6, 21170, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_6681_3 : step 3 [2015584] 5 5618 6 10 5 [6] = some (6, 28946, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_6681_4 : step 4 [2015584] 5 5618 6 10 5 [6] = none := by
  decide +kernel

theorem step_6681_5 : step 5 [2015584] 5 5618 6 10 5 [6] = none := by
  decide +kernel

theorem shape_6681 : search 186 [2015584] 5 5618 6 10 5 9 [6] =
    (((((search 185 [2015584] 6 5618 6 10 5 9 [6] ++ search 185 [2015584] 6 13394 5 9 5 9 [5]) ++ search 185 [2015584] 6 21170 4 6 5 9 [4]) ++ search 185 [2015584] 6 28946 3 1 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6681]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6681_0, step_6681_1, step_6681_2, step_6681_3, step_6681_4, step_6681_5]

theorem empty_6681 : search 186 [2015584] 5 5618 6 10 5 9 [6] = [] := by
  rw [shape_6681]
  rw [leaf_6682, empty_6683, empty_6830, leaf_6967]
  rfl
