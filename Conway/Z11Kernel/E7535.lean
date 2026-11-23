import Conway.Z11Kernel
import Conway.Z11Kernel.L7536
import Conway.Z11Kernel.L7537
import Conway.Z11Kernel.E7538
import Conway.Z11Kernel.E7588

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7535 : rowOpen [2015584] 7 96554 5 13 [5] = true := by
  decide +kernel

theorem step_7535_0 : step 0 [2015584] 7 96554 5 13 5 [5] = some (8, 96554, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_7535_1 : step 1 [2015584] 7 96554 5 13 5 [5] = some (8, 376490, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_7535_2 : step 2 [2015584] 7 96554 5 13 5 [5] = some (8, 656426, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7535_3 : step 3 [2015584] 7 96554 5 13 5 [5] = some (8, 936362, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7535_4 : step 4 [2015584] 7 96554 5 13 5 [5] = none := by
  decide +kernel

theorem step_7535_5 : step 5 [2015584] 7 96554 5 13 5 [5] = none := by
  decide +kernel

theorem shape_7535 : search 184 [2015584] 7 96554 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 96554 5 13 5 9 [5] ++ search 183 [2015584] 8 376490 4 12 5 9 [4]) ++ search 183 [2015584] 8 656426 3 9 5 9 [3]) ++ search 183 [2015584] 8 936362 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7535]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7535_0, step_7535_1, step_7535_2, step_7535_3, step_7535_4, step_7535_5]

theorem empty_7535 : search 184 [2015584] 7 96554 5 13 5 9 [5] = [] := by
  rw [shape_7535]
  rw [leaf_7536, leaf_7537, empty_7538, empty_7588]
  rfl
