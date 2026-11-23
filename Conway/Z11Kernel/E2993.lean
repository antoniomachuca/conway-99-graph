import Conway.Z11Kernel
import Conway.Z11Kernel.L2994
import Conway.Z11Kernel.L2995
import Conway.Z11Kernel.E2996
import Conway.Z11Kernel.L3046

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2993 : rowOpen [2015584] 6 32618 6 12 [6] = true := by
  decide +kernel

theorem step_2993_0 : step 0 [2015584] 6 32618 6 12 5 [6] = some (7, 32618, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_2993_1 : step 1 [2015584] 6 32618 6 12 5 [6] = some (7, 79274, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_2993_2 : step 2 [2015584] 6 32618 6 12 5 [6] = some (7, 125930, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2993_3 : step 3 [2015584] 6 32618 6 12 5 [6] = some (7, 172586, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_2993_4 : step 4 [2015584] 6 32618 6 12 5 [6] = none := by
  decide +kernel

theorem step_2993_5 : step 5 [2015584] 6 32618 6 12 5 [6] = none := by
  decide +kernel

theorem shape_2993 : search 185 [2015584] 6 32618 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 32618 6 12 5 9 [6] ++ search 184 [2015584] 7 79274 5 11 5 9 [5]) ++ search 184 [2015584] 7 125930 4 8 5 9 [4]) ++ search 184 [2015584] 7 172586 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2993]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2993_0, step_2993_1, step_2993_2, step_2993_3, step_2993_4, step_2993_5]

theorem empty_2993 : search 185 [2015584] 6 32618 6 12 5 9 [6] = [] := by
  rw [shape_2993]
  rw [leaf_2994, leaf_2995, empty_2996, leaf_3046]
  rfl
