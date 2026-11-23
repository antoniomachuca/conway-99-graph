import Conway.Z11Kernel
import Conway.Z11Kernel.L2701
import Conway.Z11Kernel.L2702
import Conway.Z11Kernel.E2703
import Conway.Z11Kernel.L2778
import Conway.Z11Kernel.E2779

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2700 : rowOpen [2015584] 6 17066 8 24 [8] = true := by
  decide +kernel

theorem step_2700_0 : step 0 [2015584] 6 17066 8 24 5 [8] = some (7, 17066, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_2700_1 : step 1 [2015584] 6 17066 8 24 5 [8] = some (7, 63722, 7, 23, 5, [7]) := by
  decide +kernel

theorem step_2700_2 : step 2 [2015584] 6 17066 8 24 5 [8] = some (7, 110378, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_2700_3 : step 3 [2015584] 6 17066 8 24 5 [8] = some (7, 157034, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_2700_4 : step 4 [2015584] 6 17066 8 24 5 [8] = some (7, 203690, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2700_5 : step 5 [2015584] 6 17066 8 24 5 [8] = none := by
  decide +kernel

theorem shape_2700 : search 185 [2015584] 6 17066 8 24 5 9 [8] =
    (((((search 184 [2015584] 7 17066 8 24 5 9 [8] ++ search 184 [2015584] 7 63722 7 23 5 9 [7]) ++ search 184 [2015584] 7 110378 6 20 5 9 [6]) ++ search 184 [2015584] 7 157034 5 15 5 9 [5]) ++ search 184 [2015584] 7 203690 4 8 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2700]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2700_0, step_2700_1, step_2700_2, step_2700_3, step_2700_4, step_2700_5]

theorem empty_2700 : search 185 [2015584] 6 17066 8 24 5 9 [8] = [] := by
  rw [shape_2700]
  rw [leaf_2701, leaf_2702, empty_2703, leaf_2778, empty_2779]
  rfl
