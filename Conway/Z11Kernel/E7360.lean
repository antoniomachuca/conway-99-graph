import Conway.Z11Kernel
import Conway.Z11Kernel.L7361
import Conway.Z11Kernel.E7362
import Conway.Z11Kernel.L7476
import Conway.Z11Kernel.E7477

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7360 : rowOpen [2015584] 6 25274 5 11 [5] = true := by
  decide +kernel

theorem step_7360_0 : step 0 [2015584] 6 25274 5 11 5 [5] = some (7, 25274, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_7360_1 : step 1 [2015584] 6 25274 5 11 5 [5] = some (7, 71930, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_7360_2 : step 2 [2015584] 6 25274 5 11 5 [5] = some (7, 118586, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_7360_3 : step 3 [2015584] 6 25274 5 11 5 [5] = some (7, 165242, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_7360_4 : step 4 [2015584] 6 25274 5 11 5 [5] = none := by
  decide +kernel

theorem step_7360_5 : step 5 [2015584] 6 25274 5 11 5 [5] = none := by
  decide +kernel

theorem shape_7360 : search 185 [2015584] 6 25274 5 11 5 9 [5] =
    (((((search 184 [2015584] 7 25274 5 11 5 9 [5] ++ search 184 [2015584] 7 71930 4 10 5 9 [4]) ++ search 184 [2015584] 7 118586 3 7 5 9 [3]) ++ search 184 [2015584] 7 165242 2 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7360]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7360_0, step_7360_1, step_7360_2, step_7360_3, step_7360_4, step_7360_5]

theorem empty_7360 : search 185 [2015584] 6 25274 5 11 5 9 [5] = [] := by
  rw [shape_7360]
  rw [leaf_7361, empty_7362, leaf_7476, empty_7477]
  rfl
