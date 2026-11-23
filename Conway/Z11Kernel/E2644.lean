import Conway.Z11Kernel
import Conway.Z11Kernel.L2645
import Conway.Z11Kernel.E2646
import Conway.Z11Kernel.E2700
import Conway.Z11Kernel.E2828
import Conway.Z11Kernel.E2993
import Conway.Z11Kernel.L3047

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2644 : rowOpen [2015584] 5 1514 10 28 [10] = true := by
  decide +kernel

theorem step_2644_0 : step 0 [2015584] 5 1514 10 28 5 [10] = some (6, 1514, 10, 28, 5, [10]) := by
  decide +kernel

theorem step_2644_1 : step 1 [2015584] 5 1514 10 28 5 [10] = some (6, 9290, 9, 27, 5, [9]) := by
  decide +kernel

theorem step_2644_2 : step 2 [2015584] 5 1514 10 28 5 [10] = some (6, 17066, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_2644_3 : step 3 [2015584] 5 1514 10 28 5 [10] = some (6, 24842, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_2644_4 : step 4 [2015584] 5 1514 10 28 5 [10] = some (6, 32618, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_2644_5 : step 5 [2015584] 5 1514 10 28 5 [10] = some (6, 40394, 5, 3, 5, [5]) := by
  decide +kernel

theorem shape_2644 : search 186 [2015584] 5 1514 10 28 5 9 [10] =
    (((((search 185 [2015584] 6 1514 10 28 5 9 [10] ++ search 185 [2015584] 6 9290 9 27 5 9 [9]) ++ search 185 [2015584] 6 17066 8 24 5 9 [8]) ++ search 185 [2015584] 6 24842 7 19 5 9 [7]) ++ search 185 [2015584] 6 32618 6 12 5 9 [6]) ++ search 185 [2015584] 6 40394 5 3 5 9 [5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2644]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2644_0, step_2644_1, step_2644_2, step_2644_3, step_2644_4, step_2644_5]

theorem empty_2644 : search 186 [2015584] 5 1514 10 28 5 9 [10] = [] := by
  rw [shape_2644]
  rw [leaf_2645, empty_2646, empty_2700, empty_2828, empty_2993, leaf_3047]
  rfl
