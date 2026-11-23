import Conway.Z11Kernel
import Conway.Z11Kernel.L5034
import Conway.Z11Kernel.L5035
import Conway.Z11Kernel.E5036
import Conway.Z11Kernel.E5083
import Conway.Z11Kernel.L5178

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5033 : rowOpen [2015584] 6 3026 8 22 [8] = true := by
  decide +kernel

theorem step_5033_0 : step 0 [2015584] 6 3026 8 22 5 [8] = some (7, 3026, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_5033_1 : step 1 [2015584] 6 3026 8 22 5 [8] = some (7, 49682, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_5033_2 : step 2 [2015584] 6 3026 8 22 5 [8] = some (7, 96338, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_5033_3 : step 3 [2015584] 6 3026 8 22 5 [8] = some (7, 142994, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_5033_4 : step 4 [2015584] 6 3026 8 22 5 [8] = some (7, 189650, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_5033_5 : step 5 [2015584] 6 3026 8 22 5 [8] = none := by
  decide +kernel

theorem shape_5033 : search 185 [2015584] 6 3026 8 22 5 9 [8] =
    (((((search 184 [2015584] 7 3026 8 22 5 9 [8] ++ search 184 [2015584] 7 49682 7 21 5 9 [7]) ++ search 184 [2015584] 7 96338 6 18 5 9 [6]) ++ search 184 [2015584] 7 142994 5 13 5 9 [5]) ++ search 184 [2015584] 7 189650 4 6 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5033]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5033_0, step_5033_1, step_5033_2, step_5033_3, step_5033_4, step_5033_5]

theorem empty_5033 : search 185 [2015584] 6 3026 8 22 5 9 [8] = [] := by
  rw [shape_5033]
  rw [leaf_5034, leaf_5035, empty_5036, empty_5083, leaf_5178]
  rfl
