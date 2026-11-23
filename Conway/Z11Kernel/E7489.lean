import Conway.Z11Kernel
import Conway.Z11Kernel.L7490
import Conway.Z11Kernel.E7491
import Conway.Z11Kernel.L7519
import Conway.Z11Kernel.L7520
import Conway.Z11Kernel.L7521

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7489 : rowOpen [2015584, 2124794] 5 4106 8 20 [8, 12] = true := by
  decide +kernel

theorem step_7489_0 : step 0 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = some (6, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7489_1 : step 1 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = some (6, 11882, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_7489_2 : step 2 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = some (6, 19658, 6, 16, 5, [6, 6]) := by
  decide +kernel

theorem step_7489_3 : step 3 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = some (6, 27434, 5, 11, 5, [5, 3]) := by
  decide +kernel

theorem step_7489_4 : step 4 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = some (6, 35210, 4, 4, 5, [4, 0]) := by
  decide +kernel

theorem step_7489_5 : step 5 [2015584, 2124794] 5 4106 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_7489 : search 178 [2015584, 2124794] 5 4106 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 2124794] 6 4106 8 20 5 9 [8, 12] ++ search 177 [2015584, 2124794] 6 11882 7 19 5 9 [7, 9]) ++ search 177 [2015584, 2124794] 6 19658 6 16 5 9 [6, 6]) ++ search 177 [2015584, 2124794] 6 27434 5 11 5 9 [5, 3]) ++ search 177 [2015584, 2124794] 6 35210 4 4 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7489]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7489_0, step_7489_1, step_7489_2, step_7489_3, step_7489_4, step_7489_5]

theorem empty_7489 : search 178 [2015584, 2124794] 5 4106 8 20 5 9 [8, 12] = [] := by
  rw [shape_7489]
  rw [leaf_7490, empty_7491, leaf_7519, leaf_7520, leaf_7521]
  rfl
