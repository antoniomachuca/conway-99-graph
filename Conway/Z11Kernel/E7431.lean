import Conway.Z11Kernel
import Conway.Z11Kernel.L7432
import Conway.Z11Kernel.E7433
import Conway.Z11Kernel.L7460
import Conway.Z11Kernel.L7461
import Conway.Z11Kernel.L7462

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7431 : rowOpen [2015584, 2591354] 5 4106 8 20 [8, 12] = true := by
  decide +kernel

theorem step_7431_0 : step 0 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = some (6, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7431_1 : step 1 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = some (6, 11882, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_7431_2 : step 2 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = some (6, 19658, 6, 16, 5, [6, 6]) := by
  decide +kernel

theorem step_7431_3 : step 3 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = some (6, 27434, 5, 11, 5, [5, 3]) := by
  decide +kernel

theorem step_7431_4 : step 4 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = some (6, 35210, 4, 4, 5, [4, 0]) := by
  decide +kernel

theorem step_7431_5 : step 5 [2015584, 2591354] 5 4106 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_7431 : search 178 [2015584, 2591354] 5 4106 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 2591354] 6 4106 8 20 5 9 [8, 12] ++ search 177 [2015584, 2591354] 6 11882 7 19 5 9 [7, 9]) ++ search 177 [2015584, 2591354] 6 19658 6 16 5 9 [6, 6]) ++ search 177 [2015584, 2591354] 6 27434 5 11 5 9 [5, 3]) ++ search 177 [2015584, 2591354] 6 35210 4 4 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7431]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7431_0, step_7431_1, step_7431_2, step_7431_3, step_7431_4, step_7431_5]

theorem empty_7431 : search 178 [2015584, 2591354] 5 4106 8 20 5 9 [8, 12] = [] := by
  rw [shape_7431]
  rw [leaf_7432, empty_7433, leaf_7460, leaf_7461, leaf_7462]
  rfl
